/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Record
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Record.Blocks

/-! # Complete CQ records of the actual sparse measured call -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
namespace Blocks

noncomputable section
open Execution
open scoped BigOperators
local instance {A : Type} : DecidableEq A := Classical.decEq A
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Parameters params capacity ctx) {services : ClassicalOracleModel}

def head (kind : Kind) : Circuit (Control.model services) ctx ctx false :=
  beforeReset physical.frame physical.children physical.stream physical.width
    physical.widthBound kind

def last (kind : Kind) : Circuit (Control.model services) ctx ctx false :=
  Call.tail physical.frame physical.children physical.stream physical.width
    physical.widthBound kind

abbrev Returned (kind : Kind) (History : Type) :=
  Record.StageOutput physical.frame (head (services := services) physical kind)
    (last (services := services) physical kind) History

lemma actual_code_blocks
    (scratchMask : physical.scratch.key ∉
      (CInputRef.storage physical.results.mask.toCStorageRef).storageKeys)
    (kind : Kind) (environment : (Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (returned : Returned (services := services) physical kind History) :
    (((physical.code kind).execute environment Reference state).block returned).matrix =
      ∑ original : Record.StageInput (ctx := ctx) (services := services) History,
        ∑ outcome : ResetOutcome (services := services) physical.frame,
          if Record.stageCompleteRecord physical.frame (head physical kind) (last physical kind)
              (physical.beforeRecord kind) (physical.tailRecord kind) original outcome = returned
          then
            let branch := Record.stageOperator physical.frame (head physical kind)
              (physical.beforeRecord kind) (physical.beforeOperator kind environment)
              (physical.tailOperator kind environment) environment Reference original outcome
            branch * (state.block original).matrix * branch.conjTranspose
          else 0 := by
  exact Record.executes_stage_records_blocks physical.frame environment physical.children
    physical.stream physical.width physical.widthBound
    (physical.controlledRecord physical.normalProgram .temporary)
    (physical.controlledRecord physical.forwardProgram .normal)
    (physical.controlledRecord physical.backwardProgram)
    (fun selected => physical.nativeRecord (physical.saveProgram selected))
    physical.phaseRecord physical.swapRecord
    (physical.controlledOperator physical.normalProgram .temporary environment)
    (physical.controlledOperator physical.forwardProgram .normal environment)
    (fun mode => physical.controlledOperator physical.backwardProgram mode environment)
    (fun selected => physical.nativeOperator (physical.saveProgram selected) environment)
    (physical.phaseOperator · environment) (physical.swapOperator environment)
    kind Reference state
    (physical.code_execute scratchMask kind environment Reference state) returned

end
end Blocks
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
