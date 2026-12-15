/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Reindex
import all QuantumAlg.Core.Execution.Interpret.Laws
import all QuantumAlg.Core.Execution.Context.Layout.Unitary

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Tables.Preservation

/-!
# Complete actual table-query data and physical matrix coordinates

The genuine construction and digit H keep their full chronological paths,
service state and classical Store. Independent physical and Reference row and
column indices retain every operator entry, including unencoded basis rows.
The unconditional readback equations identify the original actual execution.
-/

namespace QuantumAlg
noncomputable section
/-- Equal complete operators induce equal conjugations on any physical density. -/
private lemma applyUnitary_operator_eq {R : Register} {first second : UnitaryOperator R}
    (same : first = second) (density : DensityOperator R) :
    DensityOperator.applyUnitary first density = DensityOperator.applyUnitary second density :=
  congrArg (fun operator => DensityOperator.applyUnitary operator density) same

/-- Transporting the full joint operator back preserves both Reference coordinates. -/
private lemma joint_reindex_cancel {P A Reference : Register}
    (basis : P.Index ≃ A.Index) (operator : UnitaryOperator P) :
    UnitaryOperator.reindex (basis.symm.prodCongr (Equiv.refl Reference.Index))
      (UnitaryOperator.prodTensor (UnitaryOperator.reindex basis operator)
        (1 : UnitaryOperator Reference)) =
      UnitaryOperator.prodTensor operator (1 : UnitaryOperator Reference) := by
  apply Subtype.ext
  ext row column
  simp only [UnitaryOperator.coe_reindex, Matrix.reindex_apply, Matrix.submatrix_apply,
    UnitaryOperator.unitaryOperator_prodTensor_apply]
  change operator (basis.symm (basis row.1)) (basis.symm (basis column.1)) *
      (1 : UnitaryOperator Reference) row.2 column.2 =
    operator row.1 column.1 * (1 : UnitaryOperator Reference) row.2 column.2
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

end
end QuantumAlg

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
namespace Factory.Prepared.Tables

open Execution EncodedBit ClassicalRoutines.EllipticCurve

noncomputable section

/-- The same retained stream bit followed by the original selected address prefix. -/
def digitWord (w : Nat) (stream : Fin 2) (lowWidth : Nat) (bounded : lowWidth ≤ 15) :
    EncodedBit.Word (prefixEncoding w) (lowWidth + 1) :=
  ⟨fun index => BinaryLabelEncoding.prodRightBit (RuntimeWorkspace.encoding w)
    (Window.encoding (w + 1)) (Window.digitBit (w + 1) stream lowWidth bounded index)⟩

/-- No original digit position is repeated by the complete-bank physical embedding. -/
lemma digitWord_distinct (w : Nat) (stream : Fin 2) (lowWidth : Nat) (bounded : lowWidth ≤ 15) :
    Function.Injective fun index => ((digitWord w stream lowWidth bounded).bit index).wire := by
  intro first second same
  apply Window.digitBit_injective (w + 1) stream lowWidth bounded
  apply Fin.ext
  have positions := congrArg Fin.val same
  change (RuntimeWorkspace.encoding w).width +
      (Window.digitBit (w + 1) stream lowWidth bounded first).wire.val =
    (RuntimeWorkspace.encoding w).width +
      (Window.digitBit (w + 1) stream lowWidth bounded second).wire.val at positions
  exact Nat.add_left_cancel positions

/-- One actual native H bank acts on precisely the selected whole digit of the same bank. -/
def digitProgram {ctx : RuntimeCtx .quantum} (w : Nat)
    (sameWires : (QubitLayout.canonical (prefixEncoding w).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (stream : Fin 2) (lowWidth : Nat) (bounded : lowWidth ≤ 15) :
    UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout :=
  unitaryOfEqualWires (QubitLayout.canonical (prefixEncoding w).width).toQuantum
    ctx.quantumLayout sameWires
    (EncodedBit.WindowLookup.wordHadamardProgram (QubitLayout.canonical (prefixEncoding w).width)
      .empty (digitWord w stream lowWidth bounded) (digitWord_distinct w stream lowWidth bounded))

/-- The real unitary instruction keeps its charged native H bank and complete context. -/
def digitCode {ctx : RuntimeCtx .quantum} (w : Nat)
    (sameWires : (QubitLayout.canonical (prefixEncoding w).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (services : ClassicalOracleModel) (stream : Fin 2) (lowWidth : Nat)
    (bounded : lowWidth ≤ 15) : Circuit (StoredWordInput.model services) ctx ctx :=
  .unitary (digitProgram w sameWires stream lowWidth bounded)

/-- The original chronological paths retained by construction before the real digit H. -/
def entryHistory (base : RuntimeCtx .quantum) (w capacity baseCount : Nat)
    (empty : base.quantumWires = []) (services : ClassicalOracleModel)
    (input : CInputRef base (Input.shape w capacity)) (window : Nat)
    (rowIndex : Fin (2 * (baseCount + 1))) (History : Type) : Type :=
  ((History × (Seed.withCoordinates base w capacity baseCount empty services input).Path) ×
    (Seed.load base w capacity baseCount empty services input).Path) ×
      (WindowTables.TableFrame.runtimeCircuit (model := StoredWordInput.model services)
        (ctx := arrayContext base w capacity baseCount empty window) (width := w)
        (window := window)
        (Five.frameAt (window := window) (scratchFrame base w capacity baseCount empty)
          rowIndex)).Path

/-- The same inferred finite chronological paths are shared by every consumer of the carrier. -/
instance entryHistory_fintype (base : RuntimeCtx .quantum) (w capacity baseCount : Nat)
    (empty : base.quantumWires = []) (services : ClassicalOracleModel)
    (input : CInputRef base (Input.shape w capacity)) (window : Nat)
    (rowIndex : Fin (2 * (baseCount + 1))) (History : Type) [Fintype History] :
    Fintype (entryHistory base w capacity baseCount empty services input
      window rowIndex History) := by
  unfold entryHistory
  infer_instance

/-- The original construction exposes its complete actual carrier before digit H consumes it. -/
def preQueryState (base : RuntimeCtx .quantum) (w capacity baseCount : Nat)
    (empty : base.quantumWires = []) (services : ClassicalOracleModel)
    (input : CInputRef base (Input.shape w capacity)) (window : Nat)
    (rowIndex : Fin (2 * (baseCount + 1)))
    (environment : (StoredWordInput.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History)) :
    State (arrayContext base w capacity baseCount empty window) Reference
      (services.HiddenState ×
        entryHistory base w capacity baseCount empty services input window rowIndex History) :=
  entryState base w capacity baseCount empty services input window rowIndex
    environment Reference state

/-- The actual H instruction consumes the same paid builder's complete output state. -/
def queryState (base : RuntimeCtx .quantum) (w capacity baseCount : Nat)
    (empty : base.quantumWires = []) (services : ClassicalOracleModel)
    (input : CInputRef base (Input.shape w capacity))
    (stream : Fin 2) (lowWidth : Nat) (bounded : lowWidth ≤ 15)
    (rowIndex : Fin (2 * (baseCount + 1)))
    (environment : (StoredWordInput.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History)) :
    State (arrayContext base w capacity baseCount empty (lowWidth + 1)) Reference
      (services.HiddenState ×
        (entryHistory base w capacity baseCount empty services input (lowWidth + 1)
          rowIndex History × Unit)) :=
  (digitCode w (array_wires base w capacity baseCount empty (lowWidth + 1)) services
    stream lowWidth bounded).execute environment Reference
    (preQueryState base w capacity baseCount empty services input (lowWidth + 1) rowIndex
      environment Reference state)

/-- Every physical row of the actual complete query bank, including unencoded basis values. -/
abbrev QueryBasis (w : Nat) :=
  (QubitLayout.canonical (prefixEncoding w).width).toQuantum.Basis

/-- The full query matrix retains independent physical and Reference row and column indices. -/
def queryMatrix (base : RuntimeCtx .quantum) (w capacity baseCount : Nat)
    (empty : base.quantumWires = []) (services : ClassicalOracleModel)
    (input : CInputRef base (Input.shape w capacity))
    (stream : Fin 2) (lowWidth : Nat) (bounded : lowWidth ≤ 15)
    (rowIndex : Fin (2 * (baseCount + 1)))
    (environment : (StoredWordInput.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History))
    (returned : Store (arrayContext base w capacity baseCount empty (lowWidth + 1)) ×
      (services.HiddenState ×
        (entryHistory base w capacity baseCount empty services input (lowWidth + 1)
          rowIndex History × Unit))) :
    Matrix (QueryBasis w × Reference.Index) (QueryBasis w × Reference.Index) ℂ :=
  fun first second =>
    ((queryState base w capacity baseCount empty services input stream lowWidth bounded rowIndex
      environment Reference state).block returned).matrix
      (basisOfEqualWires (QubitLayout.canonical (prefixEncoding w).width).toQuantum
        (arrayContext base w capacity baseCount empty (lowWidth + 1)).quantumLayout
        (array_wires base w capacity baseCount empty (lowWidth + 1)) first.1, first.2)
      (basisOfEqualWires (QubitLayout.canonical (prefixEncoding w).width).toQuantum
        (arrayContext base w capacity baseCount empty (lowWidth + 1)).quantumLayout
        (array_wires base w capacity baseCount empty (lowWidth + 1)) second.1, second.2)

/-- Encoded semantic values select their own original full physical rows. -/
def queryLabel (w : Nat) (value : Prefix w) : QueryBasis w :=
  (QubitLayout.canonical _).basisEquiv.symm ((prefixEncoding w).encode value)

end
end Factory.Prepared.Tables
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
namespace Factory.Prepared.Tables
open Execution EncodedBit ClassicalRoutines.EllipticCurve
noncomputable section
variable (base : RuntimeCtx .quantum) (w capacity baseCount : Nat)
  (empty : base.quantumWires = []) (window : Nat)

/-- A complete physical label at the actual constructed-table entry. -/
def labelBasis (value : Prefix w) :
    (arrayContext base w capacity baseCount empty window).register.Index :=
  basisOfEqualWires (QubitLayout.canonical (prefixEncoding w).width).toQuantum
    (arrayContext base w capacity baseCount empty window).quantumLayout
    (array_wires base w capacity baseCount empty window)
    ((QubitLayout.canonical _).basisEquiv.symm ((prefixEncoding w).encode value))

/-- The complete label is the original ordered-wire physical basis transport. -/
lemma labelBasis_definition (value : Prefix w) :
    labelBasis base w capacity baseCount empty window value =
      basisOfEqualWires (QubitLayout.canonical (prefixEncoding w).width).toQuantum
        (arrayContext base w capacity baseCount empty window).quantumLayout
        (array_wires base w capacity baseCount empty window)
        ((QubitLayout.canonical _).basisEquiv.symm ((prefixEncoding w).encode value)) := rfl

/-- Returning through the actual physical wire equivalence recovers the complete encoded label. -/
lemma labelBasis_physical (value : Prefix w) :
    (basisOfEqualWires (QubitLayout.canonical (prefixEncoding w).width).toQuantum
      (arrayContext base w capacity baseCount empty window).quantumLayout
      (array_wires base w capacity baseCount empty window)).symm
        (labelBasis base w capacity baseCount empty window value) =
      (QubitLayout.canonical _).basisEquiv.symm ((prefixEncoding w).encode value) :=
  Equiv.symm_apply_apply _ _
end
end Factory.Prepared.Tables
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
namespace Factory.Prepared.Tables
open Execution EncodedBit ClassicalRoutines.EllipticCurve
noncomputable section
variable (base : RuntimeCtx .quantum) (w capacity baseCount : Nat)
  (empty : base.quantumWires = []) (input : CInputRef base (Input.shape w capacity))
  (services : ClassicalOracleModel)
  (environment : (StoredWordInput.model services).Environment) (Reference : Register)
  {History : Type} [Fintype History]
  (state : State base Reference (services.HiddenState × History))

/-- The typed producer is definitionally the original complete construction state. -/
lemma preQueryState_execute (window : Nat) (rowIndex : Fin (2 * (baseCount + 1))) :
    preQueryState base w capacity baseCount empty services input window rowIndex
      environment Reference state =
      entryState base w capacity baseCount empty services input window rowIndex
        environment Reference state := rfl

/-- The explicit carrier retains the identical actual H execution and full chronological record. -/
lemma queryState_execute (stream : Fin 2) (lowWidth : Nat) (bounded : lowWidth ≤ 15)
    (rowIndex : Fin (2 * (baseCount + 1))) :
    queryState base w capacity baseCount empty services input stream lowWidth bounded rowIndex
      environment Reference state =
      (digitCode w (array_wires base w capacity baseCount empty (lowWidth + 1)) services
        stream lowWidth bounded).execute environment Reference
        (entryState base w capacity baseCount empty services input (lowWidth + 1) rowIndex
          environment Reference state) := rfl

/-- Every physical and reference matrix coordinate is read back without dropping a fiber. -/
lemma queryMatrix_apply (stream : Fin 2) (lowWidth : Nat) (bounded : lowWidth ≤ 15)
    (rowIndex : Fin (2 * (baseCount + 1))) (returned)
    (first second : QueryBasis w × Reference.Index) :
    queryMatrix base w capacity baseCount empty services input stream lowWidth bounded rowIndex
      environment Reference state returned first second =
      ((queryState base w capacity baseCount empty services input stream lowWidth bounded rowIndex
        environment Reference state).block returned).matrix
        (basisOfEqualWires (QubitLayout.canonical (prefixEncoding w).width).toQuantum
          (arrayContext base w capacity baseCount empty (lowWidth + 1)).quantumLayout
          (array_wires base w capacity baseCount empty (lowWidth + 1)) first.1, first.2)
        (basisOfEqualWires (QubitLayout.canonical (prefixEncoding w).width).toQuantum
          (arrayContext base w capacity baseCount empty (lowWidth + 1)).quantumLayout
          (array_wires base w capacity baseCount empty (lowWidth + 1)) second.1, second.2) := rfl

/-- Both independent encoded rows retain the original actual operator entries. -/
lemma queryMatrix_labels (stream : Fin 2) (lowWidth : Nat) (bounded : lowWidth ≤ 15)
    (rowIndex : Fin (2 * (baseCount + 1))) (returned) (first second : Prefix w)
    (firstReference secondReference : Reference.Index) :
    queryMatrix base w capacity baseCount empty services input stream lowWidth bounded rowIndex
      environment Reference state returned
        (queryLabel w first, firstReference) (queryLabel w second, secondReference) =
      ((queryState base w capacity baseCount empty services input stream lowWidth bounded rowIndex
        environment Reference state).block returned).matrix
        (labelBasis base w capacity baseCount empty (lowWidth + 1) first, firstReference)
        (labelBasis base w capacity baseCount empty (lowWidth + 1) second, secondReference) := rfl

end
end Factory.Prepared.Tables
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
namespace Factory.Prepared.Tables
open Execution EncodedBit ClassicalRoutines.EllipticCurve
noncomputable section
variable (base : RuntimeCtx .quantum) (w capacity baseCount : Nat)
  (empty : base.quantumWires = []) (input : CInputRef base (Input.shape w capacity))
  (services : ClassicalOracleModel)
  (environment : (StoredWordInput.model services).Environment) (Reference : Register)
  {History : Type} [Fintype History]
  (state : State base Reference (services.HiddenState × History))

/-- Complete canonical physical register of the actual query bank. -/
def physicalRegister (w : Nat) : Register :=
  (QubitLayout.canonical (prefixEncoding w).width).toQuantum.register

/-- The complete actual native H operator uses the same physical register as both densities. -/
def physicalHadamard (w : Nat) (stream : Fin 2) (lowWidth : Nat) (bounded : lowWidth ≤ 15)
    (environment : OracleModel.empty.Interpretation) : UnitaryOperator (physicalRegister w) :=
  (WindowLookup.wordHadamardProgram (QubitLayout.canonical (prefixEncoding w).width)
    .empty (digitWord w stream lowWidth bounded)
    (digitWord_distinct w stream lowWidth bounded)).matrix environment

/-- The typed physical operator is exactly the original complete native H matrix. -/
lemma physicalHadamard_matrix (w : Nat) (stream : Fin 2) (lowWidth : Nat)
    (bounded : lowWidth ≤ 15) (environment : OracleModel.empty.Interpretation) :
    physicalHadamard w stream lowWidth bounded environment =
      (WindowLookup.wordHadamardProgram (QubitLayout.canonical (prefixEncoding w).width)
        .empty (digitWord w stream lowWidth bounded)
        (digitWord_distinct w stream lowWidth bounded)).matrix environment := rfl

/-- Exact ordered-wire transport keeps every independent Reference coordinate. -/
def physicalBasis (window : Nat) :
    ((arrayContext base w capacity baseCount empty window).register.prod Reference).Index ≃
      ((physicalRegister w).prod Reference).Index :=
  (basisOfEqualWires (QubitLayout.canonical (prefixEncoding w).width).toQuantum
    (arrayContext base w capacity baseCount empty window).quantumLayout
    (array_wires base w capacity baseCount empty window)).symm.prodCongr
      (Equiv.refl Reference.Index)

/-- Complete native H transport preserves every physical and external Reference coordinate. -/
lemma physicalHadamard_transport (stream : Fin 2) (lowWidth : Nat) (bounded : lowWidth ≤ 15)
    (environment : OracleModel.empty.Interpretation) :
    UnitaryOperator.reindex
      (physicalBasis base w capacity baseCount empty Reference (lowWidth + 1))
      (UnitaryOperator.prodTensor
        ((digitProgram w (array_wires base w capacity baseCount empty (lowWidth + 1))
          stream lowWidth bounded).matrix environment)
        (1 : UnitaryOperator Reference)) =
      UnitaryOperator.prodTensor (physicalHadamard w stream lowWidth bounded environment)
        (1 : UnitaryOperator Reference) := by
  unfold physicalBasis physicalHadamard
  simp only [digitProgram, unitaryOfEqualWires_matrix]
  exact joint_reindex_cancel
    (P := physicalRegister w)
    (A := (arrayContext base w capacity baseCount empty (lowWidth + 1)).register)
    (Reference := Reference)
    (basisOfEqualWires (QubitLayout.canonical (prefixEncoding w).width).toQuantum
      (arrayContext base w capacity baseCount empty (lowWidth + 1)).quantumLayout
      (array_wires base w capacity baseCount empty (lowWidth + 1)))
    ((WindowLookup.wordHadamardProgram (QubitLayout.canonical (prefixEncoding w).width)
      .empty (digitWord w stream lowWidth bounded)
      (digitWord_distinct w stream lowWidth bounded)).matrix environment)

/-- The complete actual pre-H fiber as a physical density operator. -/
def entryDensity (window : Nat) (rowIndex : Fin (2 * (baseCount + 1)))
    (original : Store (arrayContext base w capacity baseCount empty window) ×
      (services.HiddenState ×
        entryHistory base w capacity baseCount empty services input window rowIndex History)) :
    DensityOperator ((physicalRegister w).prod Reference) :=
  ((preQueryState base w capacity baseCount empty services input window rowIndex
    environment Reference state).block original).reindex
      (physicalBasis base w capacity baseCount empty Reference window)

/-- The complete actual post-H fiber retains every physical and Reference matrix entry. -/
def queryDensity (stream : Fin 2) (lowWidth : Nat) (bounded : lowWidth ≤ 15)
    (rowIndex : Fin (2 * (baseCount + 1)))
    (returned : Store (arrayContext base w capacity baseCount empty (lowWidth + 1)) ×
      (services.HiddenState × (entryHistory base w capacity baseCount empty services input
        (lowWidth + 1) rowIndex History × Unit))) :
    DensityOperator ((physicalRegister w).prod Reference) :=
  ((queryState base w capacity baseCount empty services input stream lowWidth bounded rowIndex
    environment Reference state).block returned).reindex
      (physicalBasis base w capacity baseCount empty Reference (lowWidth + 1))

/-- The full physical density matrix is the original complete actual query matrix. -/
lemma queryDensity_matrix (stream : Fin 2) (lowWidth : Nat) (bounded : lowWidth ≤ 15)
    (rowIndex : Fin (2 * (baseCount + 1))) (returned) :
    (queryDensity base w capacity baseCount empty input services environment Reference state
      stream lowWidth bounded rowIndex returned).matrix =
      queryMatrix base w capacity baseCount empty services input stream lowWidth bounded rowIndex
        environment Reference state returned := rfl

/-- Both independent pre-H physical and Reference indices read the original actual block. -/
lemma entryDensity_apply (window : Nat) (rowIndex : Fin (2 * (baseCount + 1))) (original)
    (first second : QueryBasis w × Reference.Index) :
    (entryDensity base w capacity baseCount empty input services environment Reference state
      window rowIndex original).matrix first second =
      ((preQueryState base w capacity baseCount empty services input window rowIndex
        environment Reference state).block original).matrix
        (basisOfEqualWires (QubitLayout.canonical (prefixEncoding w).width).toQuantum
          (arrayContext base w capacity baseCount empty window).quantumLayout
          (array_wires base w capacity baseCount empty window) first.1, first.2)
        (basisOfEqualWires (QubitLayout.canonical (prefixEncoding w).width).toQuantum
          (arrayContext base w capacity baseCount empty window).quantumLayout
          (array_wires base w capacity baseCount empty window) second.1, second.2) := rfl


private lemma unitary_reindexed_block {ctx : RuntimeCtx .quantum}
    {model : ClassicalOracleModel} {H : Type} [Fintype H] {R : Register}
    (environment : (StoredWordInput.model model).Environment) (reference : Register)
    (initial : State ctx reference (model.HiddenState × H))
    (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (basis : (ctx.register.prod reference).Index ≃ R.Index)
    (operator : UnitaryOperator R)
    (same : UnitaryOperator.reindex basis (UnitaryOperator.prodTensor
      (body.matrix environment.quantum) (1 : UnitaryOperator reference)) = operator)
    (store : Store ctx) (hidden : model.HiddenState) (history : H) :
    (((Circuit.unitary (operations := BitWord.model) (classicalOracles := model)
      (allowAllocation := true) body).execute environment reference initial).block
      (store, (hidden, (history, ())))).reindex basis =
      DensityOperator.applyUnitary operator
        ((initial.block (store, (hidden, history))).reindex basis) := by
  rw [Circuit.execute_unitary_block, DensityOperator.applyUnitary_reindex]
  exact applyUnitary_operator_eq same _

attribute [local irreducible] Circuit.execute entryHistory entryState

/-- Actual H conjugation retains the complete Store, service state and original History. -/
lemma actual_conjugation (stream : Fin 2) (lowWidth : Nat) (bounded : Nat.le lowWidth 15)
    (rowIndex : Fin (Nat.mul 2 (Nat.succ baseCount)))
    (store : Store (arrayContext base w capacity baseCount empty (Nat.succ lowWidth)))
    (hidden : services.HiddenState)
    (history : entryHistory base w capacity baseCount empty services input
      (Nat.succ lowWidth) rowIndex History) :
    queryDensity base w capacity baseCount empty input services environment Reference state
      stream lowWidth bounded rowIndex (store, (hidden, (history, ()))) =
      DensityOperator.applyUnitary
        (UnitaryOperator.prodTensor
          (physicalHadamard w stream lowWidth bounded environment.quantum)
          (1 : UnitaryOperator Reference))
        (entryDensity base w capacity baseCount empty input services environment Reference state
          (Nat.succ lowWidth) rowIndex (store, (hidden, history))) := by
  let window := Nat.succ lowWidth
  let ctx := arrayContext base w capacity baseCount empty window
  let wires := array_wires base w capacity baseCount empty window
  let path := entryHistory base w capacity baseCount empty services input window rowIndex History
  let finite := entryHistory_fintype base w capacity baseCount empty services input window
    rowIndex History
  exact @unitary_reindexed_block ctx services path finite ((physicalRegister w).prod Reference)
    environment Reference
    (preQueryState base w capacity baseCount empty services input window rowIndex
      environment Reference state)
    (digitProgram (ctx := ctx) w wires stream lowWidth bounded)
    (physicalBasis base w capacity baseCount empty Reference window)
    (UnitaryOperator.prodTensor (physicalHadamard w stream lowWidth bounded environment.quantum)
      (1 : UnitaryOperator Reference))
    (physicalHadamard_transport base w capacity baseCount empty Reference
      stream lowWidth bounded environment.quantum) store hidden history


end
end Factory.Prepared.Tables
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
