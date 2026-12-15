/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Unlookup
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Reset
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Division.Columns.Native
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Blocks
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Swap.Window
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage.Direct.Character.Full

/-! # Exact full-mask reset and feedback on sparse call columns -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse.Division

noncomputable section
open Execution (Store)
open EncodedBit.WindowLookup (resultSetConstant resultConstant)

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Parameters params capacity ctx)

lemma swap_reference {services : ClassicalOracleModel}
    (state : Window.Raw capacity)
    (environment : (Control.model services).Environment) (store : Store ctx)
    {Reference : Register} (reference : Reference.Index) :
    (UnitaryOperator.prodTensor (physical.swapOperator environment store)
      (1 : UnitaryOperator Reference)).applyVec (vector physical state reference) =
      vector physical (Swap.windowStep capacity state) reference := by
  exact placed_reference physical (Swap.windowProgram capacity) environment.quantum state _
    ((Swap.window_realizes capacity environment.quantum).apply_encoded_ket state) reference

lemma reset_reference_common {services : ClassicalOracleModel}
    (state seed : Window.Raw capacity) (outcome : Fin (2 ^ capacity))
    (environment : (Control.model services).Environment) (store : Store ctx)
    {Reference : Register} (reference : Reference.Index) :
    (resetKraus (services := services) physical.frame store
      (physical.results.directOutcomePath (services := services) (QubitLayout.canonical _)
        physical.sameWires (Window.resultWord (Nat.le_refl capacity) .numerator) outcome seed)
      environment.quantum Reference).applyVec (vector physical state reference) =
      (NormalizedVector.invSqrt2 ^ capacity *
        WalshHadamard.walshSign outcome (Frame.numerator state.1)) •
        vector physical
          (resultSetConstant (Window.resultWord (Nat.le_refl capacity) .numerator) 0 state)
          reference := by
  rw [← physical.results.directOutcomePath_input_independent (services := services)
    (QubitLayout.canonical _) physical.sameWires
    (Window.resultWord (Nat.le_refl capacity) .numerator)
    (Window.resultWord_distinct (Nat.le_refl capacity) .numerator) outcome state seed]
  exact physical.results.directWordKraus_ket_full (services := services)
    (resetTarget physical.frame) (QubitLayout.canonical _) physical.sameWires
    (Window.resultWord (Nat.le_refl capacity) .numerator)
    (wordDistinct physical.frame .numerator) physical.placement store
    (Frame.numerator state.1) outcome state
    (fun index => by
      simpa only [WordPort.fieldValue_full, WordPort.value] using
        Window.resultWord_get (Nat.le_refl capacity) .numerator index state)
    environment.quantum reference

private lemma cancel_character (outcome value : Fin (2 ^ capacity))
    {R : Register} (vector : HilbertVector R) :
    (NormalizedVector.invSqrt2 ^ capacity * WalshHadamard.walshSign outcome value) •
        (WalshHadamard.walshSign outcome value • vector) =
      NormalizedVector.invSqrt2 ^ capacity • vector := by
  rw [smul_smul, mul_assoc, WalshHadamard.walshSign_mul_self, mul_one]

private def branchStore (kind : Kind) {services : ClassicalOracleModel} {History : Type}
    (original : Record.StageInput (ctx := ctx) (services := services) History)
    (path : ResetOutcome (services := services) physical.frame) : Store ctx :=
  (Record.stageResetLabel physical.frame (Blocks.head physical kind)
    (Record.stageBeforeLabel (Blocks.head physical kind)
      (physical.beforeRecord kind) original) path).1

private def maskedBranch (kind : Kind) {services : ClassicalOracleModel} {History : Type}
    (environment : (Control.model services).Environment) (Reference : Register)
    (original : Record.StageInput (ctx := ctx) (services := services) History)
    (path : ResetOutcome (services := services) physical.frame) :=
  Record.stageOperator physical.frame (Blocks.head physical kind)
    (physical.beforeRecord kind) (physical.beforeOperator kind environment)
    (physical.tailOperator kind environment) environment Reference original path

/-- One full reset and feedback from the same mask cancel the character
on every retained reference column for both physical call kinds. -/
lemma reset_column (kind : Kind) {services : ClassicalOracleModel} {History : Type}
    (environment : (Control.model services).Environment)
    (original : Record.StageInput (ctx := ctx) (services := services) History)
    (seed : Window.Raw capacity) (outcome : Fin (2 ^ capacity))
    {Reference : Register} (reference : Reference.Index)
    (initial current final : Window.Raw capacity) (word : Fin (2 ^ capacity))
    (read : Frame.numerator current.1 = word)
    (first : (UnitaryOperator.prodTensor (physical.beforeOperator kind environment original.1)
      (1 : UnitaryOperator Reference)).applyVec (vector physical initial reference) =
        vector physical current reference)
    (last : ∀ measured : Store ctx,
      resultConstant (measured.read (.storage physical.results.mask.toCStorageRef)) = outcome →
        (UnitaryOperator.prodTensor (physical.tailOperator kind environment measured)
          (1 : UnitaryOperator Reference)).applyVec
            (vector physical
              (resultSetConstant (Window.resultWord (Nat.le_refl capacity) .numerator) 0 current)
              reference) =
          WalshHadamard.walshSign outcome word • vector physical final reference) :
    HilbertOperator.applyVec
      (maskedBranch physical kind environment Reference original
        (physical.results.directOutcomePath (services := services) (QubitLayout.canonical _)
          physical.sameWires (Window.resultWord (Nat.le_refl capacity) .numerator) outcome seed))
      (vector physical initial reference) =
      NormalizedVector.invSqrt2 ^ capacity • vector physical final reference := by
  let path : ResetOutcome (services := services) physical.frame :=
    physical.results.directOutcomePath (services := services) (QubitLayout.canonical _)
    physical.sameWires (Window.resultWord (Nat.le_refl capacity) .numerator) outcome seed
  let measured := branchStore (services := services) physical kind original path
  have mask : resultConstant (measured.read (.storage physical.results.mask.toCStorageRef)) =
      outcome := reset_record_mask (services := services) physical.frame
    (Record.stageBeforeLabel (Blocks.head physical kind)
      (physical.beforeRecord kind) original) outcome seed
  have tailAction := last measured mask
  simp only [UnitaryOperator.applyVec] at first tailAction
  change HilbertOperator.applyVec (R := ctx.register.prod Reference)
    ((UnitaryOperator.prodTensor (physical.tailOperator kind environment measured)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference)) *
      resetKraus physical.frame
        (physical.beforeRecord (services := services) kind original.1).1 path
        environment.quantum Reference *
      (UnitaryOperator.prodTensor (physical.beforeOperator kind environment original.1)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))) _ = _
  rw [HilbertOperator.mul_applyVec,
    first,
    HilbertOperator.mul_applyVec,
    reset_reference_common (services := services) (Reference := Reference)
      physical _ seed outcome environment _ reference,
    read,
    HilbertOperator.applyVec_smul, tailAction]
  exact cancel_character outcome word _

/-- Compose the two physical columns after the reset and preserve their scalar through
the final swap. The feedback reads the recorded result of the preceding control. -/
private lemma division_tail {services : ClassicalOracleModel}
    (environment : (Control.model services).Environment) (store : Store ctx)
    (outcome word : Fin (2 ^ capacity))
    (mask : resultConstant (store.read (.storage physical.results.mask.toCStorageRef)) = outcome)
    {Reference : Register} (reference : Reference.Index)
    (initial middle : Window.Raw capacity)
    (back : (UnitaryOperator.prodTensor
      (physical.controlledOperator physical.backwardProgram .temporary environment store)
      (1 : UnitaryOperator Reference)).applyVec (vector physical initial reference) =
        vector physical middle reference)
    (phase : ∀ input : Store ctx,
      (UnitaryOperator.prodTensor (physical.phaseOperator .division environment input)
        (1 : UnitaryOperator Reference)).applyVec (vector physical middle reference) =
      WalshHadamard.walshSign
        (resultConstant (input.read (.storage physical.results.mask.toCStorageRef))) word •
        vector physical middle reference) :
    (UnitaryOperator.prodTensor (physical.tailOperator .division environment store)
      (1 : UnitaryOperator Reference)).applyVec (vector physical initial reference) =
      WalshHadamard.walshSign outcome word •
        vector physical (Swap.windowStep capacity middle) reference := by
  change (UnitaryOperator.prodTensor
    ((physical.swapOperator environment
        (physical.phaseRecord .division
          (physical.controlledRecord physical.backwardProgram .temporary store).1).1 *
      physical.phaseOperator .division environment
        (physical.controlledRecord physical.backwardProgram .temporary store).1) *
      physical.controlledOperator physical.backwardProgram .temporary environment store)
    (1 : UnitaryOperator Reference)).applyVec _ = _
  rw [← Circuit.reference_product, ← Circuit.reference_product,
    UnitaryOperator.mul_applyVec,
    back, UnitaryOperator.mul_applyVec, phase, UnitaryOperator.applyVec_smul, swap_reference]
  exact congrArg (fun index => WalshHadamard.walshSign index word • _) mask

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse.Division
