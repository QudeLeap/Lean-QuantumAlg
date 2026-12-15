/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Target
import all QuantumAlg.Core.Execution.Classical.Composition.Record
import Lean.Elab.Tactic.Omega

/-! # The original generator and target in the complete paid preparation record -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.StoredTarget

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

open Execution ClassicalRoutines ClassicalAlgorithms.Modular

private abbrev Model := targetModel .empty

variable {ctx : RuntimeCtx .quantum} {N : Nat}
  (modulus : CInputRef ctx (.unsignedWord (arithmeticBits N + 1)))
  (parameter : CInputRef ctx (ParameterShape N)) (cells : Cells ctx N)

/-- The deterministic classical setup retains the complete Reference and actual path. -/
lemma setupForOracle_execute (oracle : OracleModel)
    (environment : (targetModel oracle).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference ((targetModel oracle).HiddenState × History)) :
    (setupForOracle oracle modulus parameter cells).execute environment Reference state =
      state.mapClassical (fun entry =>
        let next := setupStepForOracle oracle modulus parameter cells entry.1
        (next.1, (entry.2.1, (entry.2.2, next.2)))) := by
  simp only [setupForOracle, Modular.NativePower.Target.code, Circuit.execute_seq,
    BitWord.bitWord_instruction_execute, Modular.NativePower.Runtime.nativePower_into_execute,
    State.mapHistory, ExecutionState.executionState_mapClassical_comp_instances]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- Names for the four written operand cells. -/
inductive OperandCell
  | generator | exponent | encoding | target
deriving DecidableEq

/-- The physical keys of the actual wired operand cells. -/
def operandKey : OperandCell → StorageKey
  | .generator => cells.generator.key
  | .exponent => cells.exponent.key
  | .encoding => cells.encodedGenerator.key
  | .target => cells.target.key

/-- The actual paid setup changes no read outside its four physically written keys. -/
lemma setupForOracle_read_other (oracle : OracleModel)
    (before : Store ctx) {shape : CShape} (other : CInputRef ctx shape)
    (free : ∀ which, operandKey cells which ∉ other.storageKeys) :
    (setupStepForOracle oracle modulus parameter cells before).1.read other =
      before.read other := by
  let width := arithmeticBits N
  let resize := Modular.NativePower.Target.resizedBase (model := targetModel oracle)
    (modulusBits N) width (.first parameter) cells.generator
  let encode := Modular.NativePower.Target.canonicalBase (model := targetModel oracle) width
    (readCell cells.generator) cells.encodedGenerator
  let subtract := Modular.NativePower.Target.subtractOne (model := targetModel oracle) width
    modulus cells.exponent
  let halve := Modular.NativePower.Target.halveExponent (model := targetModel oracle)
    width cells.exponent
  let resized := before.applyOp resize
  let encoded := resized.applyOp encode
  let decremented := encoded.applyOp subtract
  let initialized := decremented.applyOp halve
  calc
    _ = initialized.read other :=
      Modular.NativePower.Runtime.nativePower_into_read_other (model := targetModel oracle)
        modulus (readCell cells.encodedGenerator) (readCell cells.exponent)
        cells.target initialized other (free .target)
    _ = decremented.read other :=
      Store.read_applyOp_of_not_mem_storageKeys decremented halve other (free .exponent)
    _ = encoded.read other :=
      Store.read_applyOp_of_not_mem_storageKeys encoded subtract other (free .exponent)
    _ = resized.read other :=
      Store.read_applyOp_of_not_mem_storageKeys resized encode other (free .encoding)
    _ = before.read other :=
      Store.read_applyOp_of_not_mem_storageKeys before resize other (free .generator)

/-- Original RSA data read from the actual completed setup Store. -/
structure SetupValues (before after : Store ctx) : Prop where
  generator : (after.read (readCell cells.generator)).toNat =
    (before.read (.first parameter)).toNat
  modulus : (after.read modulus).toNat = N
  target : (after.read (readCell cells.target)).toNat =
    (before.read (.first parameter)).toNat ^ RSA.targetExponent N % N

private lemma outside_cell {left right : CShape} (written : CWriteRef ctx left)
    (observed : CWriteRef ctx right) (different : written.key ≠ observed.key) :
    written.key ∉ (readCell observed).storageKeys := by
  simpa only [CInputRef.storageKeys, List.mem_singleton] using different

private lemma subtract_read {width : Nat} (store : Store ctx)
    (source : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord (width + 1))) :
    ((store.applyOp
      (Modular.NativePower.Target.subtractOne (model := Model) width source output)).read
        (readCell output)).toNat =
      ((store.read source).toNat + 2 ^ (width + 1) - 1 % 2 ^ (width + 1)) %
        2 ^ (width + 1) := by
  exact congrArg CShape.Value.toNat (Store.read_applyOp_output store
    (Modular.NativePower.Target.subtractOne (model := Model) width source output))

private lemma subtract_read_exact {width : Nat} (store : Store ctx)
    (source : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord (width + 1)))
    (value : (store.read source).toNat = N) (positive : 0 < N)
    (strict : N < 2 ^ (width + 1)) :
    ((store.applyOp
      (Modular.NativePower.Target.subtractOne (model := Model) width source output)).read
        (readCell output)).toNat = N - 1 := by
  have oneFits : 1 < 2 ^ (width + 1) := Nat.one_lt_two_pow (Nat.succ_ne_zero width)
  have offset : N + 2 ^ (width + 1) - 1 = (N - 1) + 2 ^ (width + 1) := by omega
  have fits : N - 1 < 2 ^ (width + 1) := by omega
  rw [subtract_read, value, Nat.mod_eq_of_lt oneFits, offset, Nat.add_mod_right,
    Nat.mod_eq_of_lt fits]

private abbrev Width (N : Nat) := arithmeticBits N

private abbrev resizeOp := Modular.NativePower.Target.resizedBase (model := Model)
  (modulusBits N) (Width N) (.first parameter) cells.generator

private abbrev encodeOp := Modular.NativePower.Target.canonicalBase (model := Model)
  (Width N) (readCell cells.generator) cells.encodedGenerator

private abbrev subtractOp := Modular.NativePower.Target.subtractOne (model := Model)
  (Width N) modulus cells.exponent

private abbrev halveOp := Modular.NativePower.Target.halveExponent (model := Model)
  (Width N) cells.exponent

private abbrev resized (before : Store ctx) := before.applyOp (resizeOp parameter cells)
private abbrev encoded (before : Store ctx) :=
  (resized parameter cells before).applyOp (encodeOp cells)
private abbrev decremented (before : Store ctx) :=
  (encoded parameter cells before).applyOp (subtractOp modulus cells)
private abbrev initialized (before : Store ctx) :=
  (decremented modulus parameter cells before).applyOp (halveOp cells)

private lemma cell_free (distinct : Function.Injective (operandKey cells))
    {first second : OperandCell} (different : first ≠ second) :
    operandKey cells first ≠ operandKey cells second := fun same => different (distinct same)

private lemma resize_value (before : Store ctx)
    (canonical : (before.read (.first parameter)).toNat < N) :
    ((resized parameter cells before).read (readCell cells.generator)).toNat =
      (before.read (.first parameter)).toNat :=
  (congrArg CShape.Value.toNat (Store.read_applyOp_output before (resizeOp parameter cells))).trans
    (ClassicalOp.eval_wordResize_exact (modulusBits N) (Width N) ctx
      (.first parameter) cells.generator (before.read (.first parameter))
      (canonical.trans (modulus_lt_arithmeticCapacity N)))

private lemma initialized_generator (before : Store ctx)
    (distinct : Function.Injective (operandKey cells))
    (canonical : (before.read (.first parameter)).toNat < N) :
    ((initialized modulus parameter cells before).read (readCell cells.generator)).toNat =
      (before.read (.first parameter)).toNat := by
  have free := outside_cell cells.exponent cells.generator
    (cell_free cells distinct (by decide : .exponent ≠ OperandCell.generator))
  have encodedFree := outside_cell cells.encodedGenerator cells.generator
    (cell_free cells distinct (by decide : .encoding ≠ OperandCell.generator))
  have last := Store.read_applyOp_of_not_mem_storageKeys
    (decremented modulus parameter cells before) (halveOp cells) _ free
  have middle := Store.read_applyOp_of_not_mem_storageKeys
    (encoded parameter cells before) (subtractOp modulus cells) _ free
  have first := Store.read_applyOp_of_not_mem_storageKeys
    (resized parameter cells before) (encodeOp cells) _ encodedFree
  exact (congrArg CShape.Value.toNat (last.trans (middle.trans first))).trans
    (resize_value parameter cells before canonical)

private lemma initialized_encoding (before : Store ctx)
    (distinct : Function.Injective (operandKey cells))
    (spec : ModulusSpec (Width N)) (source : Residue spec)
    (canonical : (before.read (.first parameter)).toNat < N)
    (value : (before.read (.first parameter)).toNat = source.val) :
    (initialized modulus parameter cells before).read (readCell cells.encodedGenerator) =
      .canonicalResidue source.toWord := by
  have free := outside_cell cells.exponent cells.encodedGenerator
    (cell_free cells distinct (by decide : .exponent ≠ OperandCell.encoding))
  have last := Store.read_applyOp_of_not_mem_storageKeys
    (decremented modulus parameter cells before) (halveOp cells) _ free
  have middle := Store.read_applyOp_of_not_mem_storageKeys
    (encoded parameter cells before) (subtractOp modulus cells) _ free
  have first := Store.read_applyOp_output (resized parameter cells before) (encodeOp cells)
  refine (last.trans (middle.trans first)).trans ?_
  have same := (resize_value parameter cells before canonical).trans value
  change CShape.packCanonicalResidue (Width N)
    ((resized parameter cells before).read (readCell cells.generator)) = _
  generalize (resized parameter cells before).read (readCell cells.generator) = word at same ⊢
  cases word with
  | unsignedWord word => exact congrArg CShape.Value.canonicalResidue (Fin.ext same)

private lemma encoded_modulus (before : Store ctx)
    (free : ∀ which, operandKey cells which ∉ modulus.storageKeys) :
    (encoded parameter cells before).read modulus = before.read modulus :=
  (Store.read_applyOp_of_not_mem_storageKeys (resized parameter cells before)
    (encodeOp cells) modulus (free .encoding)).trans
    (Store.read_applyOp_of_not_mem_storageKeys before (resizeOp parameter cells) modulus
      (free .generator))

private lemma initialized_modulus (before : Store ctx)
    (free : ∀ which, operandKey cells which ∉ modulus.storageKeys) :
    (initialized modulus parameter cells before).read modulus = before.read modulus :=
  (Store.read_applyOp_of_not_mem_storageKeys (decremented modulus parameter cells before)
    (halveOp cells) modulus (free .exponent)).trans
    ((Store.read_applyOp_of_not_mem_storageKeys (encoded parameter cells before)
      (subtractOp modulus cells) modulus (free .exponent)).trans
      (encoded_modulus modulus parameter cells before free))

private lemma initialized_exponent (before : Store ctx)
    (free : ∀ which, operandKey cells which ∉ modulus.storageKeys)
    (positive : 0 < N) (strict : N < 2 ^ (Width N + 1))
    (modulusValue : (before.read modulus).toNat = N)
    (expected : Fin (2 ^ (Width N + 1))) (value : expected.val = RSA.targetExponent N) :
    (initialized modulus parameter cells before).read (readCell cells.exponent) =
      .unsignedWord expected := by
  have source : ((encoded parameter cells before).read modulus).toNat = N :=
    (congrArg CShape.Value.toNat (encoded_modulus modulus parameter cells before free)).trans
      modulusValue
  have decrementedValue := subtract_read_exact (width := Width N)
    (encoded parameter cells before) modulus cells.exponent source positive strict
  refine (Store.read_applyOp_output (decremented modulus parameter cells before)
    (halveOp cells)).trans ?_
  apply congrArg CShape.Value.unsignedWord
  apply Fin.ext
  change (((decremented modulus parameter cells before).read (readCell cells.exponent)).toNat /
    2) % 2 ^ (Width N + 1) = expected.val
  have target : (N - 1) / 2 = expected.val := value.symm
  rw [decrementedValue, target, Nat.mod_eq_of_lt expected.isLt]

private lemma unsignedWord_eq_of_value {width : Nat}
    (left right : CShape.Value (.unsignedWord width)) (same : left.toNat = right.toNat) :
    left = right := by
  cases left with
  | unsignedWord l =>
    cases right with
    | unsignedWord r => exact congrArg CShape.Value.unsignedWord (Fin.ext same)

/-- The real paid target is the original short-log source power on the sampled generator. -/
lemma setupForOracle_values (oracle : OracleModel) (input : Input N)
    (distinct : Function.Injective (operandKey cells))
    (modulusFree : ∀ slot, operandKey cells slot ∉ modulus.storageKeys)
    (before : Store ctx) (canonical : (before.read (.first parameter)).toNat < N) :
    (before.read modulus).toNat = N →
    SetupValues modulus parameter cells before
      (setupStepForOracle oracle modulus parameter cells before).1 := by
  intro modulusValue
  let spec : ModulusSpec (Width N) :=
    ⟨N, input.samplerInput.modulus_ge_two, (modulus_lt_arithmeticCapacity N).le⟩
  let base : Residue spec := ⟨(before.read (.first parameter)).toNat, canonical⟩
  have strict : N < 2 ^ (Width N + 1) := modulusSpec_modulus_lt_extended spec
  let exponent : ClassicalAlgorithms.Word (Width N + 1) :=
    ⟨RSA.targetExponent N, Nat.lt_of_le_of_lt (by unfold RSA.targetExponent; omega) strict⟩
  let source : Pow.Input spec (Width N + 1) := ⟨base, exponent⟩
  let loaded := initialized modulus parameter cells before
  let paid := Modular.NativePower.Runtime.intoStep (model := targetModel oracle) modulus
    (readCell cells.encodedGenerator) (readCell cells.exponent) cells.target
  have returned : (setupStepForOracle oracle modulus parameter cells before).1 =
      (paid loaded).1 := rfl
  have keptModulus : loaded.read modulus = before.read modulus :=
    initialized_modulus modulus parameter cells before modulusFree
  have readSpec : loaded.read modulus = .unsignedWord spec.extendedWord :=
    keptModulus.trans (unsignedWord_eq_of_value _ _ modulusValue)
  have encodingRead : loaded.read (readCell cells.encodedGenerator) =
      .canonicalResidue source.base.toWord :=
    initialized_encoding modulus parameter cells before distinct spec base canonical rfl
  have exponentRead : loaded.read (readCell cells.exponent) = .unsignedWord source.exponent :=
    initialized_exponent modulus parameter cells before modulusFree input.modulus_pos strict
      modulusValue exponent rfl
  have represented : Modular.NativePower.Runtime.InputRepresents
      (model := targetModel oracle) (ctx := ctx)
      (exponentWidth := Width N + 1) spec modulus (readCell cells.encodedGenerator)
      (readCell cells.exponent) loaded source := by
    change loaded.read modulus = .unsignedWord spec.extendedWord ∧
      loaded.read (readCell cells.encodedGenerator) = .canonicalResidue source.base.toWord ∧
      loaded.read (readCell cells.exponent) = .unsignedWord source.exponent
    exact ⟨readSpec, encodingRead, exponentRead⟩
  have keep {shape : CShape} (other : CInputRef ctx shape)
      (free : cells.target.key ∉ other.storageKeys) :
      (paid loaded).1.read other = loaded.read other :=
    Modular.NativePower.Runtime.nativePower_into_read_other (model := targetModel oracle)
      modulus (readCell cells.encodedGenerator) (readCell cells.exponent)
      cells.target loaded other free
  rw [returned]
  exact ⟨(congrArg CShape.Value.toNat (keep (readCell cells.generator)
    (outside_cell cells.target cells.generator (cell_free cells distinct (by decide : .target ≠
      OperandCell.generator))))).trans (initialized_generator modulus parameter cells before
        distinct canonical),
    (congrArg CShape.Value.toNat ((keep modulus (modulusFree .target)).trans
      keptModulus)).trans modulusValue,
    Modular.NativePower.Runtime.nativePower_into_toNat (model := targetModel oracle) spec modulus
      (readCell cells.encodedGenerator) (readCell cells.exponent)
      cells.target loaded source represented⟩

/-- A sampler-produced parameter gives the exact original generator and target units. -/
lemma setupForOracle_values_of_sample (oracle : OracleModel) (input : Input N)
    (distinct : Function.Injective (operandKey cells))
    (modulusFree : ∀ slot, operandKey cells slot ∉ modulus.storageKeys)
    (before : Store ctx) (modulusValue : (before.read modulus).toNat = N)
    (sample : Fin (2 ^ residueSamplingBits N))
    (stored : before.read parameter = parameterValue input sample) :
    let after := (setupStepForOracle oracle modulus parameter cells before).1
    (after.read modulus).toNat = N ∧
      (after.read (readCell cells.generator)).toNat =
        (parameterUnit (before.read parameter) : ZMod N).val ∧
      (after.read (readCell cells.target)).toNat =
        (parameterTarget (before.read parameter) : ZMod N).val := by
  let : NeZero N := input.neZero
  have generatorValue : (before.read (.first parameter)).toNat =
      (parameterUnit (before.read parameter) : ZMod N).val := by
    change (before.read parameter).first.toNat = _
    simpa only [stored, parameterUnit_parameterValue] using parameterValue_unit_toNat input sample
  have canonical := generatorValue.trans_lt (ZMod.val_lt
    (parameterUnit (before.read parameter) : ZMod N))
  have values := setupForOracle_values modulus parameter cells oracle input distinct modulusFree
    before canonical modulusValue
  refine ⟨values.modulus, values.generator.trans generatorValue, values.target.trans ?_⟩
  rw [generatorValue, ← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val,
    parameterTarget, RSA.targetUnit, Units.val_pow_eq_pow_val]

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.StoredTarget
