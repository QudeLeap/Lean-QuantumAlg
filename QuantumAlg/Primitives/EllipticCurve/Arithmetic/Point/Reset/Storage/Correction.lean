/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage.Frame
import all QuantumAlg.Components.Gates.ClassicalMask.Outcome.Physical
import all QuantumAlg.Components.Gates.ClassicalMask.Outcome.Resources

/-!
# Direct parallel correction from an actual reset result frame

The complete existing output family controls the original owned target. The
frame's own distinctness supplies the partition proof. Its packed mask and
every other original cell remain present and unchanged. Outcomes retain their
original storage roles, including retained outputs. No high bit is discarded.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Reset.Storage

open Execution Gate.ClassicalMask

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

namespace ResultFrame

variable {ctx : RuntimeCtx .quantum} {width : Nat}

/-- Read all actual binary outcomes, including every position beyond a query width. -/
def outcomeBits (frame : ResultFrame ctx width) (store : Store ctx) : Fin width → Bool :=
  fun index => decide ((store.read (.storage (frame.output index).toCStorageRef)).toFin = 1)

/-- The existing complete outcome family controls the original bank through one parallel tree. -/
def correction (frame : ResultFrame ctx width) (target : OwnedTarget ctx width)
    (oracles : OracleModel) (operations : ClassicalOpModel) (services : ClassicalOracleModel) :
    Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false :=
  outcomeCorrection target frame.output frame.outputDistinct oracles operations services

/-- Each actual destination retains its complete original classical ownership role. -/
lemma correction_inputRole (frame : ResultFrame ctx width) (target : OwnedTarget ctx width)
    (index : Fin width) :
    (outcomeLeaf target frame.output index).inputRole = (frame.output index).role := rfl

/-- The exact full-bank operator is the native mask of all actual frame outcomes,
including phase. -/
lemma correction_selectedOperator (frame : ResultFrame ctx width) (target : OwnedTarget ctx width)
    {oracles : OracleModel} (environment : oracles.Interpretation) (store : Store ctx) :
    outcomeSelectedOperator target frame.output frame.outputDistinct environment store =
      target.nativeMaskOperator environment (frame.outcomeBits store) :=
  outcomeSelectedOperator_eq_nativeMaskOperator target frame.output frame.outputDistinct
    environment store

/-- Empty width preserves the full original physical bank and every spectator. -/
lemma correction_selectedOperator_zero (frame : ResultFrame ctx 0) (target : OwnedTarget ctx 0)
    {oracles : OracleModel} (environment : oracles.Interpretation) (store : Store ctx) :
    outcomeSelectedOperator target frame.output frame.outputDistinct environment store = 1 :=
  (correction_selectedOperator frame target environment store).trans
    (OwnedTarget.ownedTarget_nativeMaskOperator_zero target environment _)

open scoped Classical in
/-- The actual correction retains the entire Store, service state, prior history and reference,
while applying the complete frame's native mask on every possibly subnormalized block. -/
lemma correction_execute (frame : ResultFrame ctx width) (target : OwnedTarget ctx width)
    (oracles : OracleModel) (operations : ClassicalOpModel) (services : ClassicalOracleModel)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (frame.correction target oracles operations services).execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (target.nativeMaskOperator environment.quantum (frame.outcomeBits entry.1))
        (1 : UnitaryOperator Reference)).mapClassical fun entry =>
          (entry.1, (entry.2.1,
            (entry.2.2, outcomeSelectedPath target frame.output frame.outputDistinct
              oracles operations services entry.1))) :=
  outcomeCorrection_execute_nativeMask target frame.output frame.outputDistinct
    oracles operations services environment Reference state

/-- The complete correction emits only the selected original-wire X events. -/
lemma correction_resourcePool (frame : ResultFrame ctx width) (target : OwnedTarget ctx width)
    (oracles : OracleModel) (operations : ClassicalOpModel) (services : ClassicalOracleModel)
    (path : (frame.correction target oracles operations services).Path) :
    ∃ selected : Nat, selected ≤ width ∧
      (frame.correction target oracles operations services).resourcePool path =
        selected • ResourcePool.singleton
          (model := .quantum AlgorithmGate.model oracles operations services)
          (.gate AlgorithmGate.Coordinate.singleQubit) :=
  outcomeCorrection_resourcePool target frame.output frame.outputDistinct
    oracles operations services path

/-- Reading the existing independent outcomes adds no second set of classical cells. -/
lemma correction_peakResidentSpace (frame : ResultFrame ctx width) (target : OwnedTarget ctx width)
    (oracles : OracleModel) (operations : ClassicalOpModel) (services : ClassicalOracleModel)
    (path : (frame.correction target oracles operations services).Path) :
    (frame.correction target oracles operations services).peakResidentSpace path =
      ctx.residentSpace :=
  outcomeCorrection_peakResidentSpace target frame.output frame.outputDistinct
    oracles operations services path

/-- The correction uses one genuinely parallel quantum layer on the actual supplied frame. -/
lemma correction_quantumTime_le (frame : ResultFrame ctx width) (target : OwnedTarget ctx width)
    (oracles : OracleModel) (operations : ClassicalOpModel) (services : ClassicalOracleModel)
    (path : (frame.correction target oracles operations services).Path) :
    (frame.correction target oracles operations services).quantumTime path ≤ 1 :=
  outcomeCorrection_quantumTime_le target frame.output frame.outputDistinct
    oracles operations services path

end ResultFrame

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Reset.Storage
