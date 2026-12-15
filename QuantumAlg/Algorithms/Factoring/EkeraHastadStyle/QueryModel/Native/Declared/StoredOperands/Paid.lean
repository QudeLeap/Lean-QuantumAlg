/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Physical
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Target.Correctness
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Classical
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Support
import all QuantumAlg.Core.Execution.Quantum.Query.Word.Instruction
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Size
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Resources
import all QuantumAlg.Components.Classical.Modular.NativePower.Depth
import all QuantumAlg.Core.Execution.Time
import all QuantumAlg.Primitives.ShortDLP.Oracle.Declared

/-!
# Paid operands and the original short-DLP query on the same Store

Run the already native modular target preparation under the original EH
oracle declaration. Its exact completed store supplies the two raw residues
to the original declared query. The old sampled parameters occur in the
correctness theorem and never select code or compute the label's target.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

abbrev paidOracle (N : Nat) := ShortDLP.declaredModel N (Native.parameters N)

variable {ctx : RuntimeCtx .quantum} {N : Nat}
    (wires : (layout N).wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (arithmeticBits N + 1)))
    (parameter : CInputRef ctx (ParameterShape N)) (cells : StoredTarget.Cells ctx N)

private abbrev actualGenerator : CInputRef ctx (.unsignedWord (arithmeticBits N)) :=
  .storage cells.generator.toCStorageRef

private abbrev actualTarget : CInputRef ctx (.unsignedWord (arithmeticBits N)) :=
  .storage cells.target.toCStorageRef

/-- The paid target setup immediately precedes a single original query on the actual bank. -/
def paidQuery : Circuit (model N) ctx ctx :=
  .seq (StoredTarget.setupForOracle (paidOracle N) modulus parameter cells)
    (invoke wires (actualGenerator cells) (actualTarget cells))

/-- The actual full classical state carries the paid operands into the original query. -/
def paidQueryRecord (before : Store ctx) :
    Store ctx × (paidQuery wires modulus parameter cells).Path :=
  let after := StoredTarget.setupStepForOracle (paidOracle N) modulus parameter cells before
  let query := descriptor wires (actualGenerator cells) (actualTarget cells)
  (after.1, (after.2, query.readWord after.1))

/-- The original legal sampler support and actual borrowed modulus read. -/
def validInputs (input : Input N) (before : Store ctx) : Prop :=
  (before.read modulus).toNat = N ∧
    ∃ sample : Fin (2 ^ residueSamplingBits N), before.read parameter = parameterValue input sample

/-- The selected application uses the old pair on the actual completed paid store. -/
lemma paidQuery_label (input : Input N)
    (distinct : Function.Injective (StoredTarget.operandKey cells))
    (modulusFree : ∀ slot, StoredTarget.operandKey cells slot ∉ modulus.storageKeys)
    (before : Store ctx) (valid : validInputs modulus parameter input before) :
    let query := descriptor wires (actualGenerator cells) (actualTarget cells)
    query.label (paidQueryRecord wires modulus parameter cells before).2.2 =
      (parameterUnit (before.read parameter), parameterTarget (before.read parameter)) := by
  obtain ⟨modulusValue, sample, stored⟩ := valid
  let _ : NeZero N := input.neZero
  have values := StoredTarget.setupForOracle_values_of_sample modulus parameter cells
    (paidOracle N) input distinct modulusFree before modulusValue sample stored
  exact invoke_label wires (actualGenerator cells) (actualTarget cells) _ _ _
    values.2.1 values.2.2

/-- Four paid setup operations, the native power, and one query are all stored in the code. -/
lemma paidQuery_size :
    (paidQuery wires modulus parameter cells).size = 18 * (arithmeticBits N + 1) + 22 := by
  unfold paidQuery StoredTarget.setupForOracle
    ClassicalRoutines.Modular.NativePower.Target.code
  simp only [Circuit.circuit_seq_size, BitWord.instruction, Circuit.circuit_classical_size,
    invoke_size, ClassicalRoutines.Modular.NativePower.Runtime.into_size]
  unfold ClassicalRoutines.Modular.NativePower.Runtime.codeSize
  omega

/-- The real modular operand preparation costs only classical time. -/
private lemma paidSetup_quantumTime
    (path : (StoredTarget.setupForOracle (paidOracle N) modulus parameter cells).Path) :
    (StoredTarget.setupForOracle (paidOracle N) modulus parameter cells).quantumTime path =
      0 := by
  let execution := StoredTarget.targetModel (paidOracle N)
  let base := CInputRef.storage cells.encodedGenerator.toCStorageRef
  let exponent := CInputRef.storage cells.exponent.toCStorageRef
  let power := ClassicalRoutines.Modular.NativePower.Runtime.into (model := execution)
    modulus base exponent cells.target
  have bound := ClassicalRoutines.Modular.NativePower.Runtime.into_depth_le (model := execution)
    modulus base exponent cells.target Resource.Event.quantumDuration path.2.2.2.2
  have powerTime : power.depth Resource.Event.quantumDuration path.2.2.2.2 = 0 := by
    apply Nat.eq_zero_of_le_zero
    simpa only [ClassicalRoutines.Modular.NativePower.Runtime.depthBound,
      ClassicalRoutines.Modular.NativePower.multiplyDepth, Resource.Event.quantumDuration,
      Nat.zero_add, Nat.add_zero, Nat.mul_zero] using bound
  change 0 + (0 + (0 + (0 + power.depth Resource.Event.quantumDuration path.2.2.2.2))) = 0
  rw [powerTime]

/-- The whole paid preparation and query still uses exactly the original one quantum step. -/
lemma paidQuery_quantumTime (path : (paidQuery wires modulus parameter cells).Path) :
    (paidQuery wires modulus parameter cells).quantumTime path = 1 := by
  rcases path with ⟨prepared, called⟩
  unfold paidQuery
  rw [Circuit.quantumTime_seq, paidSetup_quantumTime, invoke_quantumTime, Nat.zero_add]

private def originalOperator (environment : (model N).Environment) (before : Store ctx) :
    UnitaryOperator ctx.register :=
  (unitaryOfEqualWires (layout N) ctx.quantumLayout wires
    (ShortDLP.declaredCircuit AlgorithmGate.model N (Native.parameters N)
      (parameterUnit (before.read parameter)) (parameterTarget (before.read parameter)))).matrix
    environment.quantum

/-- The paid computation and original query give the exact old operator for every supported
input block, retaining the actual complete Store, history, service and Reference. -/
lemma paidQuery_storeUnitaryRecord (input : Input N) (environment : (model N).Environment)
    (distinct : Function.Injective (StoredTarget.operandKey cells))
    (modulusFree : ∀ slot, StoredTarget.operandKey cells slot ∉ modulus.storageKeys) :
    Circuit.HasStoreUnitaryRecordOn (validInputs modulus parameter input)
      (paidQuery wires modulus parameter cells) (paidQueryRecord wires modulus parameter cells)
      (originalOperator wires parameter environment) environment := by
  let setup := StoredTarget.setupForOracle (paidOracle N) modulus parameter cells
  let preparation := StoredTarget.setupStepForOracle (paidOracle N) modulus parameter cells
  let query := invoke wires (actualGenerator cells) (actualTarget cells)
  let descriptor := descriptor wires (actualGenerator cells) (actualTarget cells)
  let queryRecord : Store ctx → Store ctx × query.Path := fun store =>
    (store, descriptor.readWord store)
  let queryOp := descriptor.localOperator environment
  have prepared := Circuit.HasStoreUnitaryRecordOn.of_classical
    (validInputs modulus parameter input) setup preparation environment
    (fun reference {_} _ state =>
      StoredTarget.setupForOracle_execute modulus parameter cells
        (paidOracle N) environment reference state)
  have invoked : Circuit.HasStoreUnitaryRecordOn (fun _ => True) query queryRecord queryOp
      environment := by
    intro reference history _ state _
    unfold Circuit.ExecutesStoreUnitaryRecord
    apply (Circuit.execute_wordQuery descriptor environment reference state).trans
    exact ExecutionState.executionState_mapClassical_congr _ rfl
  have finished := Circuit.HasStoreUnitaryRecordOn.seq setup query preparation queryRecord
    (fun _ => 1) queryOp environment (validInputs modulus parameter input)
    (fun _ => True) prepared invoked (fun _ _ => trivial)
  refine finished.congr_operator (fun before valid => ?_)
  obtain ⟨modulusValue, sample, stored⟩ := valid
  let _ : NeZero N := input.neZero
  have values := StoredTarget.setupForOracle_values_of_sample modulus parameter cells
    (paidOracle N) input distinct modulusFree before modulusValue sample stored
  rw [mul_one]
  exact invoke_operator wires (actualGenerator cells) (actualTarget cells)
    environment _ _ _ values.2.1 values.2.2

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
