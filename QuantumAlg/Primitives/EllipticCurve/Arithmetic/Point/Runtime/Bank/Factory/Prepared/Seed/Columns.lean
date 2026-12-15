/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Seed.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Seed.Scope.Original
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Seeded
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Reuse

/-!
# Full columns of resident seeding and the actual first modulus load

The paid four-bit seed agrees with the original resident word at the modulus
read from the same Store. Its complete output retains the workspace, full
coordinate words, control flags and suffix. The paid loader subsequently
establishes the entire modulus workspace rather than assuming it prepared.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
namespace Factory.Prepared.Seed

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve

/-- Original seeding has an exact full Window column, including the unchanged suffix. -/
private lemma window_seed_column (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (nontrivial : 1 < modulus) (environment : OracleModel.empty.Interpretation)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)
    (suffix : Window.Address × Window.Extra capacity) :
    (Window.suffixProgram capacity
      (Inversion.Normal.Readout.seedProgram modulus capacity within nontrivial)).applyNormalized
        environment (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
          ((Window.encoding capacity).encode
            (Inversion.Normal.Readout.blank capacity input numerator flags, suffix)))) =
      NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        ((Window.encoding capacity).encode
          (Inversion.Normal.Readout.seeded modulus capacity within input numerator flags,
            suffix))) :=
  UnitaryCircuit.Realizes.onBinaryPrefix_applyNormalized_encoded_ket_of_eq
    (Frame.encoding capacity) (.prod Window.addressEncoding (Window.extraEncoding capacity))
    _ _ _ suffix
    (Inversion.Normal.Readout.seedProgram_blank modulus capacity within nontrivial
      environment input numerator flags)

/-- Loading a zero modulus is a native full-register column for any already typed context. -/
private lemma modulus_load_column {ctx : RuntimeCtx .quantum} (w : Nat)
    (sameWires : (QubitLayout.canonical (prefixEncoding w).width).toQuantum.wires =
      ctx.quantumLayout.wires) (p : Fin (2 ^ (w + 1))) (point : Window.Raw (w + 1))
    (environment : OracleModel.empty.Interpretation) :
    ((StoredWordInput.nativeAt (QubitLayout.canonical (prefixEncoding w).width) sameWires
      (StoredWordInput.loadGateList (modulusWord w) p (List.finRange (w + 1)))).matrix
      environment).applyVec
        (NormalizedVector.ket
          (basisOfEqualWires (QubitLayout.canonical _).toQuantum ctx.quantumLayout sameWires
            ((QubitLayout.canonical _).basisEquiv.symm
              ((prefixEncoding w).encode (RuntimeWorkspace.zero w, point))))).vec =
      (NormalizedVector.ket
        (basisOfEqualWires (QubitLayout.canonical _).toQuantum ctx.quantumLayout sameWires
          ((QubitLayout.canonical _).basisEquiv.symm
            ((prefixEncoding w).encode (RuntimeWorkspace.withModulus w p, point))))).vec := by
  have actual := (GateSpec.realizesList (QubitLayout.canonical (prefixEncoding w).width)
    .empty (StoredWordInput.loadGateList (modulusWord w) p (List.finRange (w + 1)))
    environment).apply_encoded_ket (RuntimeWorkspace.zero w, point)
  have loaded := load_zero w p (RuntimeWorkspace.zero w).2 point
  change GateSpec.stepList _ (RuntimeWorkspace.zero w, point) =
    (RuntimeWorkspace.withModulus w p, point) at loaded
  rw [loaded] at actual
  exact UnitaryCircuit.equalWires_apply_encoded_ket_of_eq
    ctx.quantumLayout sameWires _ environment _ _ actual

/-- Actual scope storage selects that native column through the original structural read. -/
private lemma scoped_modulus_load_column {ctx : RuntimeCtx .quantum} (w : Nat)
    (sameWires : (QubitLayout.canonical (prefixEncoding w).width).toQuantum.wires =
      ctx.quantumLayout.wires) (input : CInputRef ctx (.unsignedWord (w + 1)))
    (key : StorageKey) (fresh : key ∉ ctx.keys)
    (store : Store (ctx.addWorkspace key .bit fresh)) (point : Window.Raw (w + 1))
    (environment : OracleModel.empty.Interpretation) :
    (StoredWordScope.loadOperator (QubitLayout.canonical (prefixEncoding w).width)
      sameWires (modulusWord w) input key fresh store environment).applyVec
        (NormalizedVector.ket
          (basisOfEqualWires (QubitLayout.canonical _).toQuantum ctx.quantumLayout sameWires
            ((QubitLayout.canonical _).basisEquiv.symm
              ((prefixEncoding w).encode (RuntimeWorkspace.zero w, point))))).vec =
      (NormalizedVector.ket
        (basisOfEqualWires (QubitLayout.canonical _).toQuantum ctx.quantumLayout sameWires
          ((QubitLayout.canonical _).basisEquiv.symm
            ((prefixEncoding w).encode (RuntimeWorkspace.withModulus w
              (StoredWordInput.storedWord input (Store.popWorkspace key .bit fresh store)),
              point))))).vec := by
  have word : StoredWordInput.storedWord (StoredWordScope.source input key fresh) store =
      StoredWordInput.storedWord input (Store.popWorkspace key .bit fresh store) := by
    apply Fin.ext
    exact congrArg CShape.Value.toNat
      (Store.read_popWorkspace_underWorkspace key .bit fresh store input).symm
  dsimp only [StoredWordScope.loadOperator]
  rw [word]
  exact modulus_load_column w sameWires _ point environment

/-- A fully typed complete-bank basis avoids re-elaborating its dependent register. -/
private def bankBasis {ctx : RuntimeCtx .quantum} (w : Nat)
    (sameWires : (QubitLayout.canonical (prefixEncoding w).width).toQuantum.wires =
      ctx.quantumLayout.wires) (value : Prefix w) : ctx.register.Index :=
  basisOfEqualWires (QubitLayout.canonical (prefixEncoding w).width).toQuantum
    ctx.quantumLayout sameWires
    ((QubitLayout.canonical (prefixEncoding w).width).basisEquiv.symm
      ((prefixEncoding w).encode value))

/-- Equal physical positions identify the complete placed operator, including its complement. -/
private lemma placed_matrix_congr {sourceCount targetCount : Nat}
    (source : QuantumLayout sourceCount) (target : QuantumLayout targetCount)
    (first second : Fin sourceCount ↪ Fin targetCount)
    (firstDimensions : ∀ index,
      (source.wire index).dimension = (target.wire (first index)).dimension)
    (secondDimensions : ∀ index,
      (source.wire index).dimension = (target.wire (second index)).dimension)
    (same : first = second) (program : UnitaryCircuit AlgorithmGate.model .empty source)
    (environment : OracleModel.empty.Interpretation) :
    (UnitaryCircuit.placeAt source target first firstDimensions program).matrix environment =
      (UnitaryCircuit.placeAt source target second secondDimensions program).matrix
        environment := by
  subst second
  rfl

variable (base : RuntimeCtx .quantum) (w capacity baseCount : Nat)
  (empty : base.quantumWires = [])
  (input : CInputRef base (Input.shape w capacity))

/-- The actual source word is proof data; no modulus value selects executable syntax. -/
def modulus (store : Store (context base w capacity baseCount empty)) : Nat :=
  (store.read (modulusRead base w capacity baseCount empty input)).toNat

/-- The complete stored operand supplies the resident-width bound. -/
lemma modulus_within (store : Store (context base w capacity baseCount empty)) :
    (modulus base w capacity baseCount empty input store).size ≤ w + 1 :=
  Nat.size_le.mpr (store.read (modulusRead base w capacity baseCount empty input)).toNat_lt

/-- The complete seeded label retains this same Store's actual sampled coordinate words. -/
def label (store : Store (context base w capacity baseCount empty)) : Prefix w :=
  (RuntimeWorkspace.zero w,
    (Inversion.Normal.Readout.seeded (modulus base w capacity baseCount empty input store)
      (w + 1) (modulus_within base w capacity baseCount empty input store)
      (Window.Initialization.Fields.extend (Nat.le_succ w)
        (Gate.ClassicalMask.WordPair.value (Load.xRead base w capacity baseCount empty) store))
      (Window.Initialization.Fields.extend (Nat.le_succ w)
        (Gate.ClassicalMask.WordPair.value (Load.yRead base w capacity baseCount empty) store))
      (false, (false, false)), (0, 0)))

/-- The original N flag stays zero after actual resident seeding, independently of X and Y. -/
lemma label_normal (store : Store (context base w capacity baseCount empty)) :
    (Window.Control.normalBit (w + 1)).get
      (label base w capacity baseCount empty input store).2 = false := by
  have flags := Inversion.Normal.Readout.seeded_flags
    (modulus base w capacity baseCount empty input store) (w + 1)
    (modulus_within base w capacity baseCount empty input store)
    (Window.Initialization.Fields.extend (Nat.le_succ w)
      (Gate.ClassicalMask.WordPair.value (Load.xRead base w capacity baseCount empty) store))
    (Window.Initialization.Fields.extend (Nat.le_succ w)
      (Gate.ClassicalMask.WordPair.value (Load.yRead base w capacity baseCount empty) store))
    (false, (false, false))
  exact congrArg (fun controls : Frame.Controls => controls.2.1) flags

/-- The actual paid mask operator is the original seed placed at the proved physical suffix. -/
private lemma seedOperator_matrix (store : Store (context base w capacity baseCount empty))
    (nontrivial : 1 < modulus base w capacity baseCount empty input store)
    (environment : OracleModel.empty.Interpretation) :
    RuntimeSeed.storedOperator w (Load.windowBank base w capacity baseCount empty)
      (Initialization.windowLayout w) (window_wires base w capacity baseCount empty)
      (modulusRead base w capacity baseCount empty input) environment store =
    (UnitaryCircuit.placeAt (QubitLayout.canonical (Window.encoding (w + 1)).width).toQuantum
      (context base w capacity baseCount empty).quantumLayout
      (UnitaryCircuit.placedBinarySuffixPosition (RuntimeWorkspace.encoding w)
        (Window.encoding (w + 1)) (context base w capacity baseCount empty).quantumLayout
        (complete_wires base w capacity baseCount empty))
      (UnitaryCircuit.placedBinarySuffixDimensions (RuntimeWorkspace.encoding w)
        (Window.encoding (w + 1)) (context base w capacity baseCount empty).quantumLayout
        (complete_wires base w capacity baseCount empty))
      (Window.suffixProgram (w + 1)
        (Inversion.Normal.Readout.seedProgram (modulus base w capacity baseCount empty input store)
          (w + 1) (modulus_within base w capacity baseCount empty input store)
          nontrivial))).matrix environment := by
  have original := RuntimeSeed.storedOperator_original_program w
    (Load.windowBank base w capacity baseCount empty) (Initialization.windowLayout w)
    (window_wires base w capacity baseCount empty)
    (modulusRead base w capacity baseCount empty input) store nontrivial environment
  refine original.trans ?_
  exact placed_matrix_congr _ _ _ _ _ _ (windowPositions base w capacity baseCount empty)
    _ environment

/-- The actual paid seed operator supplies the entire seeded label, with exact phase. -/
lemma operator_column (store : Store (context base w capacity baseCount empty))
    (nontrivial : 1 < modulus base w capacity baseCount empty input store)
    (environment : OracleModel.empty.Interpretation) :
    (RuntimeSeed.storedOperator w (Load.windowBank base w capacity baseCount empty)
      (Initialization.windowLayout w) (window_wires base w capacity baseCount empty)
      (modulusRead base w capacity baseCount empty input) environment store).applyVec
        (NormalizedVector.ket
          (basis base w capacity baseCount empty
            (Load.label base w capacity baseCount empty store))).vec =
      (NormalizedVector.ket
        (basis base w capacity baseCount empty
          (label base w capacity baseCount empty input store))).vec := by
  rw [seedOperator_matrix base w capacity baseCount empty input store nontrivial environment]
  exact congrArg NormalizedVector.vec
    (UnitaryCircuit.placedBinarySuffix_applyNormalized_ket
      (RuntimeWorkspace.encoding w) (Window.encoding (w + 1))
      (context base w capacity baseCount empty).quantumLayout
      (complete_wires base w capacity baseCount empty)
      (Window.suffixProgram (w + 1)
        (Inversion.Normal.Readout.seedProgram (modulus base w capacity baseCount empty input store)
          (w + 1) (modulus_within base w capacity baseCount empty input store) nontrivial))
      environment (RuntimeWorkspace.zero w)
      (Load.label base w capacity baseCount empty store).2
      (label base w capacity baseCount empty input store).2
      (window_seed_column (modulus base w capacity baseCount empty input store) (w + 1)
        (modulus_within base w capacity baseCount empty input store) nontrivial environment
        (Window.Initialization.Fields.extend (Nat.le_succ w)
          (Gate.ClassicalMask.WordPair.value (Load.xRead base w capacity baseCount empty) store))
        (Window.Initialization.Fields.extend (Nat.le_succ w)
          (Gate.ClassicalMask.WordPair.value (Load.yRead base w capacity baseCount empty) store))
        (false, (false, false)) (0, 0)))

/-- The first charged modulus loader replaces only the zero modulus word on the full label. -/
lemma load_label (store : Store (context base w capacity baseCount empty)) :
    GateSpec.stepList (StoredWordInput.loadGateList (modulusWord w)
      (StoredWordInput.storedWord (modulusRead base w capacity baseCount empty input) store)
      (List.finRange (w + 1))) (label base w capacity baseCount empty input store) =
      (RuntimeWorkspace.withModulus w
        (StoredWordInput.storedWord (modulusRead base w capacity baseCount empty input) store),
        (label base w capacity baseCount empty input store).2) :=
  load_zero w _ (RuntimeWorkspace.zero w).2 _

/-- Removing only the lexical scratch recovers the unchanged original returned Store. -/
def callerStore (store : Store (scratchCtx base w capacity baseCount empty)) :
    Store (context base w capacity baseCount empty) :=
  Store.popWorkspace (scratchKey base w capacity baseCount empty) .bit
    (context base w capacity baseCount empty).canonicalFreshKey_fresh store

/-- Every same original read inside the scope is the corresponding popped caller read. -/
lemma callerStore_read (store : Store (scratchCtx base w capacity baseCount empty))
    {shape : CShape} (observed : CInputRef (context base w capacity baseCount empty) shape) :
    (callerStore base w capacity baseCount empty store).read observed =
      store.read (scratchInput base w capacity baseCount empty observed) :=
  Store.read_popWorkspace_underWorkspace (scratchKey base w capacity baseCount empty) .bit
    (context base w capacity baseCount empty).canonicalFreshKey_fresh store observed

/-- The actual first modulus load supplies the full label at the fixed body's entry. -/
def entryLabel (store : Store (scratchCtx base w capacity baseCount empty)) : Prefix w :=
  let caller := callerStore base w capacity baseCount empty store
  (RuntimeWorkspace.withModulus w
    (StoredWordInput.storedWord (modulusRead base w capacity baseCount empty input) caller),
    (label base w capacity baseCount empty input caller).2)

/-- The first actual loader preserves the entire caller Store, not only its modulus. -/
lemma loadRecord_callerStore (services : ClassicalOracleModel)
    (store : Store (scratchCtx base w capacity baseCount empty)) :
    callerStore base w capacity baseCount empty
      (StoredWordScope.loadRecord (services := services)
        (QubitLayout.canonical (prefixEncoding w).width)
        (complete_wires base w capacity baseCount empty) (modulusWord w)
        (modulusRead base w capacity baseCount empty input)
        (scratchKey base w capacity baseCount empty)
        (context base w capacity baseCount empty).canonicalFreshKey_fresh store).1 =
      callerStore base w capacity baseCount empty store := by
  apply Store.store_eq_of_storage_reads
  intro shape observed
  rw [callerStore_read, callerStore_read]
  exact StoredWordScope.loadRecord_other _ _ _ _ _ _ store (.storage observed)

/-- The complete entry label still has the actual N zero after the charged modulus loader. -/
lemma entryLabel_normal (store : Store (scratchCtx base w capacity baseCount empty)) :
    (Window.Control.normalBit (w + 1)).get
      (entryLabel base w capacity baseCount empty input store).2 = false :=
  label_normal base w capacity baseCount empty input
    (callerStore base w capacity baseCount empty store)

/-- The true loader operator maps the full seeded label to the same-Store complete entry label. -/
lemma loadOperator_column (store : Store (scratchCtx base w capacity baseCount empty))
    (environment : OracleModel.empty.Interpretation) :
    (StoredWordScope.loadOperator (QubitLayout.canonical (prefixEncoding w).width)
      (complete_wires base w capacity baseCount empty) (modulusWord w)
      (modulusRead base w capacity baseCount empty input)
      (scratchKey base w capacity baseCount empty)
      (context base w capacity baseCount empty).canonicalFreshKey_fresh store environment).applyVec
        (NormalizedVector.ket (basis base w capacity baseCount empty
          (label base w capacity baseCount empty input
            (callerStore base w capacity baseCount empty store)))).vec =
      (NormalizedVector.ket (basis base w capacity baseCount empty
        (entryLabel base w capacity baseCount empty input store))).vec := by
  exact scoped_modulus_load_column w (complete_wires base w capacity baseCount empty)
    (modulusRead base w capacity baseCount empty input)
    (scratchKey base w capacity baseCount empty)
    (context base w capacity baseCount empty).canonicalFreshKey_fresh store
    (label base w capacity baseCount empty input
      (callerStore base w capacity baseCount empty store)).2 environment

end
end Factory.Prepared.Seed
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
