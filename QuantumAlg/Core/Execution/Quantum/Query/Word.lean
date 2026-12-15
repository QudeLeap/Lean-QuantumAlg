/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Basic
public import QuantumAlg.Core.Base.Oracle.Placement.Construction
public import QuantumAlg.Core.Algorithm.ClassicalOp
import all QuantumAlg.Core.Base.Oracle.Placement.Construction
import all QuantumAlg.Core.Algorithm.ClassicalOp

/-!
# Stored word operands for an already declared query family

An existing query may read one directly encoded word or two previously
computed residue words. Neither form includes a caller-defined label map or
supplies an operator. The model still determines the label type, signature,
event and interpretation. Each admitted reference is part of the live context.

The paired path token records two already paid operands. Its encoding allocates
no cell and runs no arithmetic program. Each paid raw residue denotes its
existing declared unit by the unit's canonical value. Identity totalizes
the mathematical interpretation outside that representation.
-/

namespace QuantumAlg.OracleModel

/-- Closed structural sources of the word recorded by one declared query. -/
public inductive WordQuerySource (model : OracleModel) (ctx : RuntimeCtx .quantum) :
    Nat → Type where
  /-- The stored unsigned word is the declaration's existing token type. -/
  | directWord {width : Nat} (queryType : model.Query = Fin (2 ^ width))
      (input : CInputRef ctx (.unsignedWord width)) : WordQuerySource model ctx width
  /-- The two stored words represent the existing pair of unit labels. -/
  | residuePair {modulus width : Nat}
      (queryType : model.Query = ((ZMod modulus)ˣ × (ZMod modulus)ˣ))
      (coordinate : model.Coordinate) (uniform : ∀ token, model.coordinate token = coordinate)
      (first second : CInputRef ctx (.unsignedWord width)) :
      WordQuerySource model ctx (width + width)

/-- One existing query family at fixed actual operands and fixed wire positions. -/
public structure WordQuery (model : OracleModel) (ctx : RuntimeCtx .quantum)
    (tokenWidth arity : Nat) where
  /-- The actual caller operands, retained in the complete live context. -/
  source : WordQuerySource model ctx tokenWidth
  /-- All existing query instances act on the same number of qubits. -/
  signature : ∀ query, model.signature query = QuantumSignature.qubits arity
  /-- One fixed injection of the query arguments into the actual ambient wires. -/
  position : Fin arity ↪ Fin ctx.systemCount
  /-- Each selected physical system has the declaration's qubit dimension. -/
  dimensions : ∀ index, (ctx.quantumLayout.wire (position index)).dimension = 2

namespace WordQuery

variable {model : OracleModel} {ctx : RuntimeCtx .quantum} {tokenWidth arity : Nat}

/-- Resource evaluation reads the admitted coordinate without interpreting a residue label. -/
@[expose] public def coordinate (query : WordQuery model ctx tokenWidth arity)
    (word : Fin (2 ^ tokenWidth)) : model.Coordinate :=
  match query.source with
  | .directWord queryType _ => model.coordinate (cast queryType.symm word)
  | .residuePair _ coordinate _ _ _ => coordinate

noncomputable section

/-- Join or split the two already stored finite words in the logical path tag. -/
public def residuePairWordEquiv (width : Nat) :
    Fin (2 ^ width) × Fin (2 ^ width) ≃ Fin (2 ^ (width + width)) :=
  finProdFinEquiv.trans (finCongr (pow_add 2 width width).symm)

/-- Interpret a raw canonical label; the identity makes the interpretation total. -/
private def residueUnit (modulus value : Nat) : (ZMod modulus)ˣ := by
  classical
  exact if valid : ∃ unit : (ZMod modulus)ˣ, (unit : ZMod modulus).val = value
    then Classical.choose valid else 1

private lemma residueUnit_eq {modulus value : Nat} [NeZero modulus]
    (label : (ZMod modulus)ˣ) (valueEq : value = (label : ZMod modulus).val) :
    residueUnit modulus value = label := by
  have valid : ∃ unit : (ZMod modulus)ˣ, (unit : ZMod modulus).val = value :=
    ⟨label, valueEq.symm⟩
  rw [residueUnit, dite_eq_left valid]
  apply Units.ext
  apply ZMod.val_injective modulus
  exact (Classical.choose_spec valid).trans valueEq

private lemma residueUnit_fallback (modulus value : Nat)
    (invalid : ¬ ∃ unit : (ZMod modulus)ˣ, (unit : ZMod modulus).val = value) :
    residueUnit modulus value = 1 := by
  rw [residueUnit, dite_eq_right invalid]

private def sourceLabel : WordQuerySource model ctx tokenWidth →
    Fin (2 ^ tokenWidth) → model.Query
  | .directWord queryType _, word => cast queryType.symm word
  | .residuePair (modulus := modulus) (width := width) queryType _ _ _ _, word =>
      let words := (residuePairWordEquiv width).symm word
      cast queryType.symm (residueUnit modulus words.1.val, residueUnit modulus words.2.val)

/-- Select the existing declared label represented by the actual recorded word. -/
public def label (query : WordQuery model ctx tokenWidth arity)
    (word : Fin (2 ^ tokenWidth)) : model.Query :=
  sourceLabel query.source word

/-- Computable accounting agrees with the original declaration on the selected label. -/
public lemma wordQuery_coordinate_label (query : WordQuery model ctx tokenWidth arity)
    (word : Fin (2 ^ tokenWidth)) :
    query.coordinate word = model.coordinate (query.label word) := by
  cases query with
  | mk source signature position dimensions =>
    cases source with
    | directWord queryType input => rfl
    | residuePair queryType coordinate uniform first second => exact (uniform _).symm

/-- The direct operand retains its exact existing Fin token. -/
public lemma wordQuery_label_encoding (query : WordQuery model ctx tokenWidth arity)
    {queryType : model.Query = Fin (2 ^ tokenWidth)}
    {input : CInputRef ctx (.unsignedWord tokenWidth)}
    (sourceEq : query.source = .directWord queryType input)
    (word : Fin (2 ^ tokenWidth)) : cast queryType (query.label word) = word := by
  rw [label, sourceEq]
  simp only [sourceLabel, cast_cast, cast_eq]

/-- The paired label decodes into the exact originally declared units on supported words. -/
public lemma wordQuery_residue_pair_label {modulus width : Nat} [NeZero modulus]
    (query : WordQuery model ctx (width + width) arity)
    {queryType : model.Query = ((ZMod modulus)ˣ × (ZMod modulus)ˣ)}
    {coordinate : model.Coordinate}
    {uniform : ∀ token, model.coordinate token = coordinate}
    {first second : CInputRef ctx (.unsignedWord width)}
    (sourceEq : query.source = .residuePair queryType coordinate uniform first second)
    (left right : Fin (2 ^ width)) (generator target : (ZMod modulus)ˣ)
    (generatorEq : left.val = (generator : ZMod modulus).val)
    (targetEq : right.val = (target : ZMod modulus).val) :
    cast queryType (query.label (residuePairWordEquiv width (left, right))) =
      (generator, target) := by
  rw [label, sourceEq]
  simp only [sourceLabel, Equiv.symm_apply_apply, cast_cast, cast_eq]
  exact Prod.ext (residueUnit_eq generator generatorEq) (residueUnit_eq target targetEq)

/-- If a paired operand does not encode a unit, that component selects the identity. -/
public lemma wordQuery_residue_pair_left_fallback {modulus width : Nat}
    (query : WordQuery model ctx (width + width) arity)
    {queryType : model.Query = ((ZMod modulus)ˣ × (ZMod modulus)ˣ)}
    {coordinate : model.Coordinate}
    {uniform : ∀ token, model.coordinate token = coordinate}
    {first second : CInputRef ctx (.unsignedWord width)}
    (sourceEq : query.source = .residuePair queryType coordinate uniform first second)
    (left right : Fin (2 ^ width))
    (notUnit : ¬ ∃ unit : (ZMod modulus)ˣ, (unit : ZMod modulus).val = left.val) :
    (cast queryType (query.label (residuePairWordEquiv width (left, right)))).1 = 1 := by
  rw [label, sourceEq]
  simp only [sourceLabel, Equiv.symm_apply_apply, cast_cast, cast_eq]
  exact residueUnit_fallback modulus left.val notUnit

/-- The total fallback applies independently to the second stored residue. -/
public lemma wordQuery_residue_pair_right_fallback {modulus width : Nat}
    (query : WordQuery model ctx (width + width) arity)
    {queryType : model.Query = ((ZMod modulus)ˣ × (ZMod modulus)ˣ)}
    {coordinate : model.Coordinate}
    {uniform : ∀ token, model.coordinate token = coordinate}
    {first second : CInputRef ctx (.unsignedWord width)}
    (sourceEq : query.source = .residuePair queryType coordinate uniform first second)
    (left right : Fin (2 ^ width))
    (notUnit : ¬ ∃ unit : (ZMod modulus)ˣ, (unit : ZMod modulus).val = right.val) :
    (cast queryType (query.label (residuePairWordEquiv width (left, right)))).2 = 1 := by
  rw [label, sourceEq]
  simp only [sourceLabel, Equiv.symm_apply_apply, cast_cast, cast_eq]
  exact residueUnit_fallback modulus right.val notUnit

private def atSignature (token : model.Query) {signature : QuantumSignature}
    (same : model.signature token = signature)
    (position : Fin signature.systemCount ↪ Fin ctx.systemCount)
    (dimensions : ∀ index,
      (ctx.quantumLayout.wire (position index)).dimension = signature.dimension index) :
    Application model ctx.quantumLayout := by
  cases same
  exact Application.ofPositions model token ctx.quantumLayout position dimensions

private lemma atSignature_token (token : model.Query) {signature : QuantumSignature}
    (same : model.signature token = signature)
    (position : Fin signature.systemCount ↪ Fin ctx.systemCount)
    (dimensions : ∀ index,
      (ctx.quantumLayout.wire (position index)).dimension = signature.dimension index) :
    (atSignature token same position dimensions).occurrence.query = token := by
  cases same
  rfl

/-- Place exactly the type-transported token at the descriptor's fixed physical positions. -/
public def application (query : WordQuery model ctx tokenWidth arity)
    (word : Fin (2 ^ tokenWidth)) : Application model ctx.quantumLayout :=
  atSignature (query.label word) (query.signature (query.label word))
    query.position query.dimensions

/-- The placed occurrence calls the original query represented by the actual word. -/
public lemma wordQuery_application_token (query : WordQuery model ctx tokenWidth arity)
    (word : Fin (2 ^ tokenWidth)) :
    (query.application word).occurrence.query = query.label word :=
  atSignature_token _ _ _ _

/-- The emitted coordinate belongs to the same existing token as its semantics. -/
public lemma wordQuery_application_coordinate (query : WordQuery model ctx tokenWidth arity)
    (word : Fin (2 ^ tokenWidth)) :
    (query.application word).coordinate = model.coordinate (query.label word) := by
  rw [Application.oracle_application_coordinate, wordQuery_application_token]

end

end WordQuery

end QuantumAlg.OracleModel
