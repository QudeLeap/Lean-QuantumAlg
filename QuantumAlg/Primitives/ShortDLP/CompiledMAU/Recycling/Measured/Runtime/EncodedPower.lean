/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Util.Nat.FixedWidth.Unit.Word.Multiplication
import all QuantumAlg.Primitives.MAU.Exponentiation.Gidney.Measured.Runtime.Power.Arithmetic
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Placement

/-! # Actual paid Power on the original physical source carrier

The real returned record supplies coherent control/source word action beside an
arbitrary reference. Unit powers interpret actual caller reads; no inverse,
computed power or action certificate enters the execution constructor. The full
modulus includes N=1, even moduli and full capacity [GN96, 9511007.tex:214-266].
-/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.EncodedPower
noncomputable section
open Execution Execution.Instrument EncodedBit
open EncodedBit.MeasuredUncompute
open MAU.Addition.Gidney.Measured.Instruction
open ShortDLP.CompiledMAU.Recycling
open ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Multiplication.Gidney.Measured
open MAU.Multiplication.Gidney.Measured.Runtime
open MAU.Exponentiation.Gidney.Measured.Runtime
open MAU.Addition.Gidney.Measured.Runtime.Reduction
open ClassicalRoutines.Modular
open NormalizedVector
attribute [local instance] Classical.decEq
open scoped BigOperators
variable (ctx : RuntimeCtx .quantum) (width : Nat)

namespace WordCarrier
/-- The full physical frame contains this control and source with clean target and helpers. -/
def physicalLabel (width : Nat) (label : ((Qubits 1).prod (Qubits width)).Index) :
    Physical.Registers width :=
  Physical.cleanLabel width (finTwoEquiv label.1) (BitVec.ofFin label.2)

/-- Embed the mathematical control/source basis into the unchanged physical bank. -/
def embedding (width : Nat) : ((Qubits 1).prod (Qubits width)).Index ↪
    (Physical.qubits width).toQuantum.register.Index where
  toFun label := (Physical.qubits width).basisEquiv.symm
    (Physical.cleanLabel width (finTwoEquiv label.1) (BitVec.ofFin label.2))
  inj' := by
    intro first second same
    have labels := (Physical.qubits width).basisEquiv.symm.injective same
    have controls := congrArg (Physical.layout width).control.get labels
    have sources := congrArg (Physical.layout width).sourceWord labels
    change (Physical.layout width).control.get
      (Physical.cleanLabel width (finTwoEquiv first.1) (BitVec.ofFin first.2)) =
      (Physical.layout width).control.get
      (Physical.cleanLabel width (finTwoEquiv second.1) (BitVec.ofFin second.2)) at controls
    rw [Physical.cleanLabel_control, Physical.cleanLabel_control] at controls
    change (Physical.layout width).sourceWord
      (Physical.cleanLabel width (finTwoEquiv first.1) (BitVec.ofFin first.2)) =
      (Physical.layout width).sourceWord
      (Physical.cleanLabel width (finTwoEquiv second.1) (BitVec.ofFin second.2)) at sources
    rw [Physical.cleanLabel_source, Physical.cleanLabel_source] at sources
    exact Prod.ext (finTwoEquiv.injective controls) (congrArg BitVec.toFin sources)
end WordCarrier

/-- Place the complete mathematical source carrier on the original equal-wires caller. -/
def wordEmbedding
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires) :
    ((Qubits 1).prod (Qubits width)).Index ↪
    ctx.register.Index :=
  (WordCarrier.embedding width).trans
    (basisOfEqualWires (Physical.qubits width).toQuantum ctx.quantumLayout sameWires).toEmbedding

/-- Retain every arbitrary reference coordinate beside the physical source. -/
def wordJointEmbedding
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (Reference : Register) :
    (((Qubits 1).prod (Qubits width)).prod Reference).Index ↪
      (ctx.register.prod Reference).Index :=
  BasisEmbedding.withReference (wordEmbedding ctx width sameWires) Reference

/-- One mathematical physical-source ket; no execution or workspace is constructed. -/
def wordKet
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (Reference : Register) (bit : Fin 2) (input : Fin (2 ^ width))
    (reference : Reference.Index) : HilbertVector (ctx.register.prod Reference) :=
  (NormalizedVector.ket (R := ctx.register.prod Reference)
    (wordJointEmbedding ctx width sameWires Reference ((bit, input), reference))).vec

/-- The complete actual singleton input data, with its original reference and amplitude. -/
def stateExpansion
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (Reference : Register) (state : Physical.Registers width) (reference : Reference.Index)
    (scalar : Complex) : HilbertVector (ctx.register.prod Reference) :=
  encodedExpansion (ctx := ctx) (Data := Physical.Registers width)
    (encoding := Physical.encoding width) (Reference := Reference) (Index := Unit)
    (Physical.qubits width) sameWires (fun _ : Unit => state) (fun _ => reference)
    (fun _ => scalar)

/-- Singleton data of the real returned Power label, without changing its actual producer. -/
def actualExpansion
    (sameWires : (Physical.qubits (width + 1)).toQuantum.wires = ctx.quantumLayout.wires)
    (base : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2))) (index : Nat)
    (environment : model.Environment) (original : Store ctx × model.HiddenState)
    (Reference : Register) (state : Physical.Registers (width + 1))
    (reference : Reference.Index) (scalar : Complex) :
    HilbertVector (ctx.register.prod Reference) :=
  stateExpansion ctx (width + 1) sameWires Reference
    (Power.finalLabel (oracles := .empty) (services := .empty)
      (ctx := ctx) (Data := Physical.Registers (width + 1))
      (encoding := Physical.encoding (width + 1)) (width := width)
      (Physical.layout (width + 1)) base modulus index environment original state)
    reference scalar

/-- The actual singleton encoded input is its exact physical basis ket. -/
lemma word_expansion {Reference : Register}
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (label : ((Qubits 1).prod (Qubits width)).Index) (reference : Reference.Index)
    (scalar : ℂ) :
    encodedExpansion (ctx := ctx) (Data := Physical.Registers width)
        (encoding := Physical.encoding width) (Reference := Reference) (Index := Unit)
        (Physical.qubits width) sameWires
        (fun _ : Unit => WordCarrier.physicalLabel width label) (fun _ => reference)
        (fun _ => scalar) =
      scalar • (NormalizedVector.ket (R := ctx.register.prod Reference)
        (wordJointEmbedding ctx width sameWires Reference
          (label, reference))).vec := by
  dsimp only [encodedExpansion]
  rw [Fintype.sum_unique]
  have linear (coordinates : (Register.prod (Physical.qubits width).toQuantum.register
      Reference).Index ≃ (Register.prod ctx.register
        Reference).Index) (vector : HilbertVector
          (Register.prod (Physical.qubits width).toQuantum.register Reference)) :
      HilbertVector.reindex coordinates (scalar • vector) =
        scalar • HilbertVector.reindex coordinates vector := rfl
  rw [linear, HilbertVector.reindex_ket]
  rfl

/-- Scalar-one physical singleton data equals exactly the original source/reference ket. -/
private lemma word_input_data
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (Reference : Register) (bit : Fin 2) (input : Fin (2 ^ width))
    (reference : Reference.Index) :
    stateExpansion ctx width sameWires Reference (WordCarrier.physicalLabel width (bit, input))
      reference 1 = wordKet ctx width sameWires Reference bit input reference := by
  have actual := word_expansion (Reference := Reference) ctx width sameWires (bit, input)
    reference (1 : Complex)
  exact actual.trans (one_smul Complex _)

/-- The clean physical word representation has the same singleton expansion. -/
lemma clean_expansion {Reference : Register}
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (bit : Fin 2) (input : BitVec width) (reference : Reference.Index) (scalar : Complex) :
    encodedExpansion (ctx := ctx) (Data := Physical.Registers width)
        (encoding := Physical.encoding width) (Reference := Reference) (Index := Unit)
        (Physical.qubits width) sameWires
      (fun _ : Unit => Physical.cleanLabel width (finTwoEquiv bit) input)
      (fun _ => reference) (fun _ => scalar) =
    scalar • (NormalizedVector.ket (R := ctx.register.prod Reference)
      (wordJointEmbedding ctx width sameWires Reference
        ((bit, input.toFin), reference))).vec := by
  have actual := word_expansion (Reference := Reference) ctx width sameWires (bit,
    input.toFin) reference scalar
  simpa only [WordCarrier.physicalLabel, BitVec.ofFin_toFin] using actual

/-- Control, source, target, every helper and flag determine the complete physical label. -/
lemma physical_label_eq (first second : Physical.Registers width)
    (controlSame : (Physical.layout width).control.get first =
      (Physical.layout width).control.get second)
    (sourceSame : (Physical.layout width).sourceWord first =
      (Physical.layout width).sourceWord second)
    (targetSame : (Physical.layout width).targetWord first =
      (Physical.layout width).targetWord second)
    (helpersSame : ∀ helper, ((Physical.layout width).clean helper).get first =
      ((Physical.layout width).clean helper).get second)
    (flagSame : (Physical.layout width).flag.get first = (Physical.layout width).flag.get second) :
    first = second := by
  apply Physical.label_ext width
  intro port
  rcases port with singleton | rest
  · cases singleton
    exact controlSame
  · rcases rest with input | rest
    · have bits := congrArg (fun word : BitVec width => word.toNat.testBit input.val) sourceSame
      exact (Layout.multiplicationSourceWord_bit (Physical.layout width) first input.val
        input.isLt).symm.trans (bits.trans
          (Layout.multiplicationSourceWord_bit (Physical.layout width) second input.val input.isLt))
    · rcases rest with output | rest
      · have bits := congrArg (fun word : BitVec width => word.toNat.testBit output.val) targetSame
        exact (Layout.multiplicationTargetWord_bit (Physical.layout width) first output.val
          output.isLt).symm.trans (bits.trans
            (Layout.multiplicationTargetWord_bit (Physical.layout width) second output.val
              output.isLt))
      · rcases rest with helper | singleton
        · exact helpersSame helper
        · cases singleton
          exact flagSame

/-- The actual returned field reads determine its complete clean physical label. -/
lemma clean_label_of_reads (final : Physical.Registers width)
    (control : Bool) (output : BitVec width)
    (controlRead : (Physical.layout width).control.get final = control)
    (sourceRead : ((Physical.layout width).sourceWord final).toNat = output.toNat)
    (targetRead : ((Physical.layout width).targetWord final).toNat = 0)
    (helperRead : ∀ helper, ((Physical.layout width).clean helper).get final = false)
    (flagRead : (Physical.layout width).flag.get final = false) :
    final = Physical.cleanLabel width control output := by
  apply physical_label_eq width
  · exact controlRead.trans (Physical.cleanLabel_control width control output).symm
  · apply BitVec.eq_of_toNat_eq
    exact sourceRead.trans
      (congrArg BitVec.toNat (Physical.cleanLabel_source width control output)).symm
  · apply BitVec.eq_of_toNat_eq
    have right : ((Physical.layout width).targetWord
        (Physical.cleanLabel width control output)).toNat = 0 := by
      have zero : (0 : BitVec width).toNat = 0 := by rfl
      exact (congrArg BitVec.toNat (Physical.cleanLabel_target width control output)).trans zero
    exact targetRead.trans right.symm
  · intro helper
    exact (helperRead helper).trans
      ((Physical.cleanLabel_helpers width control output).1 helper).symm
  · exact flagRead.trans (Physical.cleanLabel_helpers width control output).2.symm

/-- Interpret the actual enabled arithmetic through the full-capacity unit-word map. -/
def selectedWord {width : Nat} (modulus : Fin (2 ^ width + 1)) (positive : 0 < modulus.val)
    (unit : (ZMod modulus.val)ˣ) (control : Bool) (input : BitVec width) : BitVec width :=
  if control then BitVec.ofFin
    (QuantumAlg.Nat.FixedWidth.unitProductWord modulus positive unit input.toFin)
  else input

/-- The interpreted source has the exact enabled modular value and disabled original value. -/
lemma selectedWord_value {width : Nat} (modulus : Fin (2 ^ width + 1))
    (positive : 0 < modulus.val) (unit : (ZMod modulus.val)ˣ)
    (control : Bool) (input : BitVec width) :
    (selectedWord modulus positive unit control input).toNat =
      if control then (unit : ZMod modulus.val).val * input.toNat % modulus.val else input.toNat :=
    by
  cases control <;> rfl

/-- The independent canonical word image of the interpreted selected unit power. -/
def imageWord (N : Nat) (positive : 0 < N) (fitted : N ≤ 2 ^ width) (unit : (ZMod N)ˣ)
    (index : Nat) (control : Bool) (input : BitVec width) : BitVec width :=
  selectedWord (width := width) ⟨N, Nat.lt_succ_of_le fitted⟩ positive
    (unit ^ (2 ^ index : Nat)) control input

/-- The independent image retains the exact enabled modular value and disabled source. -/
lemma imageWord_value (N : Nat) (positive : 0 < N) (fitted : N ≤ 2 ^ width)
    (unit : (ZMod N)ˣ) (index : Nat) (control : Bool) (input : BitVec width) :
    (imageWord width N positive fitted unit index control input).toNat =
      if control then ((unit ^ (2 ^ index : Nat) : (ZMod N)ˣ) : ZMod N).val *
        input.toNat % N else input.toNat :=
  selectedWord_value (width := width) ⟨N, Nat.lt_succ_of_le fitted⟩ positive
    (unit ^ (2 ^ index : Nat)) control input

/-- The full independent physical output contains the canonical image and original clean fields. -/
def imagePhysical (N : Nat) (positive : 0 < N) (fitted : N ≤ 2 ^ width) (unit : (ZMod N)ˣ)
    (index : Nat) (control : Bool) (input : BitVec width) : Physical.Registers width :=
  Physical.cleanLabel width control (imageWord width N positive fitted unit index control input)

/-- The independent logical output index preserves the original control bit. -/
def imageIndex (N : Nat) (positive : 0 < N) (fitted : N ≤ 2 ^ width) (unit : (ZMod N)ˣ)
    (index : Nat) (bit : Fin 2) (input : Fin (2 ^ width)) : Fin 2 × Fin (2 ^ width) :=
  (bit, (imageWord width N positive fitted unit index (finTwoEquiv bit)
    (BitVec.ofFin input)).toFin)

/-- The independent complete output ket remains on the original bank beside the reference. -/
def imageKet
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (Reference : Register) (N : Nat) (positive : 0 < N) (fitted : N ≤ 2 ^ width)
    (unit : (ZMod N)ˣ) (index : Nat) (bit : Fin 2) (input : Fin (2 ^ width))
    (reference : Reference.Index) : HilbertVector (ctx.register.prod Reference) :=
  (NormalizedVector.ket (R := ctx.register.prod Reference)
    (wordJointEmbedding ctx width sameWires Reference
      (imageIndex width N positive fitted unit index bit input, reference))).vec

/-- Positive and fitted natural bounds transport across the proved actual read equality. -/
private lemma read_bounds {actual expected : Nat} (same : actual = expected)
    (positive : 0 < expected) (fitted : expected ≤ 2 ^ width) :
    0 < actual ∧ actual ≤ 2 ^ width := by
  cases same
  exact ⟨positive, fitted⟩

/-- The exact clean target read is the original zero word, independently of code. -/
lemma clean_target (width : Nat) (control : Bool) (input : BitVec width) :
    ((Physical.layout width).targetWord (Physical.cleanLabel width control input)).toNat = 0 :=
  (congrArg (fun word : BitVec width => word.toNat)
    (Physical.cleanLabel_target width control input)).trans (by rfl)

/-- The original clean physical frame initializes the actual arithmetic scan. -/
lemma clean_ready (width modulus : Nat) (positive : 0 < modulus)
    (control : Bool) (input : BitVec width) :
    MAC.Ready (Physical.layout width) modulus (Physical.cleanLabel width control input) := by
  have helpers := Physical.cleanLabel_helpers width control input
  refine ⟨helpers.1, helpers.2, ?_⟩
  rw [Physical.cleanLabel_target]
  exact positive

/-- Only an enabled physical source consumes the canonicality hypothesis. -/
lemma clean_bound (width modulus : Nat) (control : Bool) (input : BitVec width)
    (canonical : control = true → input.toNat < modulus) :
    (Physical.layout width).control.get (Physical.cleanLabel width control input) = true →
      ((Physical.layout width).sourceWord (Physical.cleanLabel width control input)).toNat <
        modulus := by
  simpa only [Physical.cleanLabel_control, Physical.cleanLabel_source] using canonical

/-- Equal actual and interpreted moduli preserve the powered unit's canonical value. -/
private lemma readUnit_pow_value {actual expected : Nat} (same : actual = expected)
    (unit : (ZMod expected)ˣ) (count : Nat) :
    ((Prepared.unitAtRead same unit ^ count : (ZMod actual)ˣ) : ZMod actual).val =
      ((unit ^ count : (ZMod expected)ˣ) : ZMod expected).val := by
  cases same
  rfl

/-- Normalize only the independent input fields and the proved modulus read equality. -/
private lemma clean_formula_at (width actual expected : Nat) (same : actual = expected)
    (unit : (ZMod expected)ˣ) (count : Nat) (control : Bool) (input : BitVec width) :
    (if (Physical.layout width).control.get (Physical.cleanLabel width control input) then
      (((Prepared.unitAtRead same unit ^ count : (ZMod actual)ˣ) : ZMod actual).val *
        ((Physical.layout width).sourceWord (Physical.cleanLabel width control input)).toNat) %
          actual else
      ((Physical.layout width).sourceWord (Physical.cleanLabel width control input)).toNat) =
    (if control then ((unit ^ count : (ZMod expected)ˣ) : ZMod expected).val * input.toNat %
      expected else input.toNat) := by
  rw [Physical.cleanLabel_control, Physical.cleanLabel_source, readUnit_pow_value, same]

/-- A scalar actual read transports to the same canonical interpreted unit value. -/
private lemma read_base_value {actual expected value : Nat} (same : actual = expected)
    (unit : (ZMod expected)ˣ) (base : value = (unit : ZMod expected).val) :
    value = (Prepared.unitAtRead same unit : ZMod actual).val :=
  base.trans (Prepared.unitAtRead_value same unit).symm

/-- A canonical natural bound transports across the actual modulus read equality. -/
private lemma read_lt {actual expected value : Nat} (same : actual = expected)
    (bound : value < expected) : value < actual := by
  cases same
  exact bound

/-- Independent physical input reads give precisely the mathematical image-word value. -/
private lemma image_from_reads (width actual N : Nat) (same : actual = N)
    (positive : 0 < N) (fitted : N ≤ 2 ^ width) (unit : (ZMod N)ˣ)
    (index : Nat) (control : Bool) (input : BitVec width) :
    (if (Physical.layout width).control.get (Physical.cleanLabel width control input) then
      (((Prepared.unitAtRead same unit ^ (2 ^ index : Nat) : (ZMod actual)ˣ) :
        ZMod actual).val *
        ((Physical.layout width).sourceWord (Physical.cleanLabel width control input)).toNat) %
          actual else
      ((Physical.layout width).sourceWord (Physical.cleanLabel width control input)).toNat) =
      (imageWord width N positive fitted unit index control input).toNat :=
  (clean_formula_at width actual N same unit (2 ^ index : Nat) control input).trans
    (imageWord_value width N positive fitted unit index control input).symm

/-- The actual label map uses a named mathematical modulus tied to the original read. -/
private lemma power_clean_label_at
    (base : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (index : Nat) (environment : model.Environment)
    (original : Store ctx × model.HiddenState) (N : Nat)
    (readMod : (original.1.read modulus).toNat = N)
    (positive : 0 < N) (fitted : N ≤ 2 ^ (width + 1)) (unit : (ZMod N)ˣ)
    (baseValue : (original.1.read base).toNat = (unit : ZMod N).val)
    (control : Bool) (input : BitVec (width + 1))
    (canonical : control = true → input.toNat < N) :
    Power.finalLabel (oracles := .empty) (services := .empty)
      (ctx := ctx) (Data := Physical.Registers (width + 1))
      (encoding := Physical.encoding (width + 1)) (width := width)
      (Physical.layout (width + 1)) base modulus index environment original
      (Physical.cleanLabel (width + 1) control input) =
    imagePhysical (width + 1) N positive fitted unit index control input := by
  let output := imageWord (width + 1) N positive fitted unit index control input
  let readUnit := Prepared.unitAtRead readMod unit
  have actualBounds := read_bounds (width := width + 1) readMod positive fitted
  have actualPositive := actualBounds.1
  have actualFitted := actualBounds.2
  have actualBase := read_base_value readMod unit baseValue
  have actualCanonical : control = true → input.toNat < (original.1.read modulus).toNat :=
    fun enabled => read_lt readMod (canonical enabled)
  have ready := clean_ready (width + 1) (original.1.read modulus).toNat actualPositive control
    input
  have bound := clean_bound (width + 1) (original.1.read modulus).toNat control input
    actualCanonical
  have values := Power.power_positive_values (oracles := .empty) (services := .empty)
    (ctx := ctx) (Data := Physical.Registers (width + 1))
    (encoding := Physical.encoding (width + 1)) (width := width)
    (Physical.layout (width + 1)) base modulus index environment original actualPositive
    actualFitted readUnit actualBase (Physical.cleanLabel (width + 1) control input) ready
    bound (clean_target (width + 1) control input)
  have framed := Power.power_positive_frame (oracles := .empty) (services := .empty)
    (ctx := ctx) (Data := Physical.Registers (width + 1))
    (encoding := Physical.encoding (width + 1)) (width := width)
    (Physical.layout (width + 1)) base modulus index environment original actualPositive
    actualFitted (Physical.cleanLabel (width + 1) control input) ready bound
  have source := values.1.trans (image_from_reads (width + 1)
    (original.1.read modulus).toNat N readMod positive fitted unit index control input)
  have helpers := Physical.cleanLabel_helpers (width + 1) control input
  exact clean_label_of_reads (width + 1) _ control output
    (framed.2.2.1.trans (Physical.cleanLabel_control (width + 1) control input))
    source values.2
    (fun helper => (framed.1 helper).trans (helpers.1 helper))
    (framed.2.1.trans helpers.2)

/-- The actual paid Power return has the complete interpreted physical label. -/
lemma power_clean_label
    (base : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (index : Nat) (environment : model.Environment)
    (original : Store ctx × model.HiddenState)
    (positive : 0 < (original.1.read modulus).toNat)
    (fitted : (original.1.read modulus).toNat ≤ 2 ^ (width + 1))
    (unit : (ZMod (original.1.read modulus).toNat)ˣ)
    (baseValue : (original.1.read base).toNat =
      (unit : ZMod (original.1.read modulus).toNat).val)
    (control : Bool) (input : BitVec (width + 1))
    (canonical : control = true → input.toNat < (original.1.read modulus).toNat) :
    Power.finalLabel (oracles := .empty) (services := .empty)
      (ctx := ctx)
      (Data := Physical.Registers (width + 1)) (encoding := Physical.encoding (width + 1))
      (width := width) (Physical.layout (width + 1))
      base modulus index environment original
      (Physical.cleanLabel (width + 1) control input) =
    imagePhysical (width + 1) (original.1.read modulus).toNat positive fitted unit index
      control input := by
  exact power_clean_label_at ctx width base modulus index environment original
    (original.1.read modulus).toNat rfl positive fitted unit baseValue control input canonical



/-- Specialize the full actual label equality to the mathematical source basis. -/
lemma specialize_label
    (base : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (index : Nat) (environment : model.Environment)
    (original : Store ctx × model.HiddenState)
    (positive : 0 < (original.1.read modulus).toNat)
    (fitted : (original.1.read modulus).toNat ≤ 2 ^ (width + 1))
    (unit : (ZMod (original.1.read modulus).toNat)ˣ)
    (baseValue : (original.1.read base).toNat =
      (unit : ZMod (original.1.read modulus).toNat).val)
    (control : Bool) (input : Fin (2 ^ (width + 1)))
    (canonical : control = true → input.val < (original.1.read modulus).toNat) :
    Power.finalLabel (oracles := .empty) (services := .empty)
      (ctx := ctx)
      (Data := Physical.Registers (width + 1)) (encoding := Physical.encoding (width + 1))
      (width := width) (Physical.layout (width + 1))
      base modulus index environment original
        (Physical.cleanLabel (width + 1) control (BitVec.ofFin input)) =
    imagePhysical (width + 1) (original.1.read modulus).toNat positive fitted unit index
      control (BitVec.ofFin input) := by
  let word : BitVec (width + 1) := BitVec.ofFin input
  have canonicalWord : control = true → word.toNat < (original.1.read modulus).toNat := by
    intro enabled
    simpa only [word, BitVec.toNat_ofFin] using canonical enabled
  exact power_clean_label (ctx := ctx)
    (width := width) base modulus index environment original positive fitted unit baseValue
    control word canonicalWord

/-- The actual output expansion is interpreted at its proved named modulus read. -/
private lemma selected_encoded_expansion_at
    (sameWires : (Physical.qubits (width + 1)).toQuantum.wires = ctx.quantumLayout.wires)
    (base : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (index : Nat) (environment : model.Environment)
    (original : Store ctx × model.HiddenState) (N : Nat)
    (readMod : (original.1.read modulus).toNat = N)
    (positive : 0 < N) (fitted : N ≤ 2 ^ (width + 1)) (unit : (ZMod N)ˣ)
    (baseValue : (original.1.read base).toNat = (unit : ZMod N).val)
    (Reference : Register) (bit : Fin 2) (input : Fin (2 ^ (width + 1)))
    (reference : Reference.Index) (scalar : Complex) (canonical : input.val < N) :
    actualExpansion ctx width sameWires base modulus index environment original Reference
      (WordCarrier.physicalLabel (width + 1) (bit, input)) reference scalar =
    scalar • imageKet ctx (width + 1) sameWires Reference N positive fitted unit index
      bit input reference := by
  dsimp only
  have bound : (BitVec.ofFin input : BitVec (width + 1)).toNat < N := canonical
  have mapped := power_clean_label_at ctx width base modulus index environment original N
    readMod positive fitted unit baseValue (finTwoEquiv bit) (BitVec.ofFin input) (fun _ => bound)
  have update := congrArg (fun state : Physical.Registers (width + 1) =>
    stateExpansion ctx (width + 1) sameWires Reference state reference scalar) mapped
  exact update.trans (clean_expansion (Reference := Reference) ctx (width + 1) sameWires bit
    (imageWord (width + 1) N positive fitted unit index (finTwoEquiv bit)
      (BitVec.ofFin input)) reference scalar)


/-- Expand the actual paid output label without changing its reference or amplitude. -/
lemma selected_encoded_expansion
    (sameWires : (Physical.qubits (width + 1)).toQuantum.wires = ctx.quantumLayout.wires)
    (base : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (index : Nat) (environment : model.Environment)
    (original : Store ctx × model.HiddenState)
    (positive : 0 < (original.1.read modulus).toNat)
    (fitted : (original.1.read modulus).toNat ≤ 2 ^ (width + 1))
    (unit : (ZMod (original.1.read modulus).toNat)ˣ)
    (baseValue : (original.1.read base).toNat =
      (unit : ZMod (original.1.read modulus).toNat).val)
    (Reference : Register) (bit : Fin 2) (input : Fin (2 ^ (width + 1)))
    (reference : Reference.Index) (scalar : Complex)
    (canonical : input.val < (original.1.read modulus).toNat) :
    actualExpansion ctx width sameWires base modulus index environment original Reference
      (WordCarrier.physicalLabel (width + 1) (bit, input)) reference scalar =
    scalar • imageKet ctx (width + 1) sameWires Reference (original.1.read modulus).toNat
      positive fitted unit index
      bit input reference := by
  exact selected_encoded_expansion_at ctx width sameWires base modulus index environment original
    (original.1.read modulus).toNat rfl positive fitted unit baseValue Reference bit input reference
    scalar canonical



/-- The two real MAC prefixes contribute their chronological measurement scalars. -/
def powerScalar
    (base : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (index : Nat) (environment : model.Environment)
    (original : Store ctx × model.HiddenState) : Complex :=
  let current := NativePower.wordRead (Row.weightCell ctx
    (width + 1))
  let source := Row.underWeight modulus (width + 1)
  let loaded := (Power.enteredResult (oracles := .empty) (services := .empty)
    base modulus index original).1
  let prepared := (Prepared.produced current source environment loaded).1.1
  MAC.prefixScalar (oracles := .empty) (services := .empty)
    (Prepared.under current (width + 1)) (Prepared.under source (width + 1)) prepared
      (width + 1) le_rfl *
    MAC.prefixScalar (oracles := .empty) (services := .empty)
      (NativePower.wordRead (Row.weightCell
        (Prepared.preparedCtx (Row.weightCtx ctx
          (width + 1)) (width + 1)) (width + 1)))
      (Row.underWeight (Prepared.under source (width + 1)) (width + 1))
      (Negative.prepared
        (ClassicalRoutines.NumberTheory.Checked.Native.decisionRead
          (Prepared.inverseCell (Row.weightCtx ctx
            (width + 1)) (width + 1)))
        (Prepared.under source (width + 1)) prepared) (width + 1) le_rfl

namespace Format
variable {ctx : RuntimeCtx .quantum} {Data : Type} {encoding : BinaryLabelEncoding Data}

/-- The original coherent input is the same complete encoded expansion. -/
lemma coherent_eq_encoded (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    {Reference : Register} {Index : Type} [Fintype Index]
    (state : Index → Data) (reference : Index → Reference.Index) (amplitude : Index → Complex) :
    Scope.coherentVector (ctx := ctx) (Data := Data) (encoding := encoding)
        (Reference := Reference) (Index := Index) physical sameWires state reference amplitude =
      encodedExpansion (ctx := ctx) (Data := Data) (encoding := encoding)
        (Reference := Reference) (Index := Index) physical sameWires state reference
          amplitude := rfl

/-- Transport the real coherent action to encoded expansions on the same register. -/
lemma coherent_action_encoded (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    {Reference : Register} {Index : Type} [Fintype Index]
    {before after : Index → Data} {reference : Index → Reference.Index}
    {amplitude finalAmplitude : Index → Complex}
    {operator : HilbertOperator (ctx.register.prod Reference)}
    (actual : (HilbertOperator.applyVec (R := ctx.register.prod Reference) operator)
      (Scope.coherentVector (ctx := ctx) (Data := Data) (encoding := encoding)
        (Reference := Reference) (Index := Index) physical sameWires before reference amplitude) =
        Scope.coherentVector (ctx := ctx) (Data := Data) (encoding := encoding)
        (Reference := Reference) (Index := Index) physical sameWires after reference
          finalAmplitude) :
    HilbertOperator.applyVec
      (R := ctx.register.prod Reference) operator (encodedExpansion (ctx := ctx) (Data :=
        Data) (encoding := encoding)
        (Reference := Reference) (Index := Index) physical sameWires before reference amplitude) =
      encodedExpansion (ctx := ctx) (Data := Data) (encoding := encoding)
        (Reference := Reference) (Index := Index) physical sameWires after reference
          finalAmplitude := by
  exact (congrArg (HilbertOperator.applyVec (R := ctx.register.prod Reference) operator)
    (coherent_eq_encoded (ctx := ctx) (Data := Data) (encoding := encoding)
        (Reference := Reference) (Index := Index) physical sameWires before reference
          amplitude)).symm.trans
      (actual.trans (coherent_eq_encoded (ctx := ctx) (Data := Data) (encoding := encoding)
        (Reference := Reference) (Index := Index) physical sameWires after reference
          finalAmplitude))

end Format

/-- The original actual Power record acts on the complete conditional-canonical input. -/
lemma power_encoded_ket
    (sameWires : (Physical.qubits (width + 1)).toQuantum.wires = ctx.quantumLayout.wires)
    (base : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (index : Nat) (environment : model.Environment)
    (original : Store ctx × model.HiddenState)
    (positive : 0 < (original.1.read modulus).toNat)
    (fitted : (original.1.read modulus).toNat ≤ 2 ^ (width + 1)) :
    let child := Power.positiveActual (oracles := .empty) (services := .empty)
      (ctx := ctx)
      (Data := Physical.Registers (width + 1)) (encoding := Physical.encoding (width + 1))
      (width := width)
      (Physical.layout (width + 1)) (Physical.qubits (width + 1))
      sameWires base modulus index environment
    letI : Fintype child.1 := child.2.1
    ∀ outcome, child.2.2.operator original outcome = 0 ∨
      ∀ (Reference : Register) (state : Physical.Registers (width + 1))
        (reference : Reference.Index),
      MAC.Ready (Physical.layout (width + 1)) (original.1.read modulus).toNat state →
      ((Physical.layout (width + 1)).control.get state = true →
        ((Physical.layout (width + 1)).sourceWord state).toNat <
          (original.1.read modulus).toNat) →
      HilbertOperator.applyVec (R := ctx.register.prod Reference)
        (referenceLift (Local := ctx.register) Reference (child.2.2.operator original outcome))
        (stateExpansion ctx (width + 1) sameWires Reference state reference 1) =
      actualExpansion ctx width sameWires base modulus index environment original Reference
        state reference (powerScalar ctx width base modulus index environment original)
          := by
  dsimp only
  let child := Power.positiveActual (oracles := .empty) (services := .empty)
      (ctx := ctx)
      (Data := Physical.Registers (width + 1)) (encoding := Physical.encoding (width + 1))
      (width := width)
    (Physical.layout (width + 1)) (Physical.qubits (width + 1))
    sameWires base modulus index environment
  let : Fintype child.1 := child.2.1
  intro outcome
  have actual := Power.power_positive_action (oracles := .empty) (services := .empty)
      (ctx := ctx)
      (Data := Physical.Registers (width + 1)) (encoding := Physical.encoding (width + 1))
      (width := width)
    (Physical.layout (width + 1)) (Physical.qubits (width + 1))
    sameWires base modulus index environment original
    positive fitted outcome
  rcases actual with zero | action
  · exact Or.inl zero
  · right
    intro Reference state reference ready bound
    have vector := Format.coherent_action_encoded (ctx := ctx)
      (Data := Physical.Registers (width + 1)) (encoding := Physical.encoding (width + 1))
      (Reference := Reference) (Index := Unit) (Physical.qubits (width + 1))
      sameWires
      (action Reference Unit (fun _ => state) (fun _ => reference) (fun _ => 1)
        (fun _ => ready) (fun _ => bound))
    simpa only [stateExpansion, actualExpansion, powerScalar, one_mul] using vector

/-- Transport an exact vector action through equal input and output representations. -/
lemma vector_transport {R : Register} (operator : HilbertOperator R)
    {input encodedInput encodedOutput output : HilbertVector R}
    (inputEq : encodedInput = input)
    (action : (HilbertOperator.applyVec (R := R) operator) encodedInput = encodedOutput)
    (outputEq : encodedOutput = output) : (HilbertOperator.applyVec (R := R) operator) input
      = output := by
  rw [← inputEq]
  exact action.trans outputEq

/-- Internal linear-algebra transport of a proved encoded equation; it selects no code. -/
private lemma transport_word_at
    (sameWires : (Physical.qubits (width + 1)).toQuantum.wires = ctx.quantumLayout.wires)
    (base : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (index : Nat) (environment : model.Environment)
    (original : Store ctx × model.HiddenState) (N : Nat)
    (readMod : (original.1.read modulus).toNat = N)
    (positive : 0 < N) (fitted : N ≤ 2 ^ (width + 1)) (unit : (ZMod N)ˣ)
    (baseValue : (original.1.read base).toNat = (unit : ZMod N).val)
    (Reference : Register) (matrix : HilbertOperator (ctx.register.prod Reference))
    (acted : ∀ (state : Physical.Registers (width + 1)) (reference : Reference.Index),
      MAC.Ready (Physical.layout (width + 1)) (original.1.read modulus).toNat state →
      ((Physical.layout (width + 1)).control.get state = true →
        ((Physical.layout (width + 1)).sourceWord state).toNat <
          (original.1.read modulus).toNat) →
      HilbertOperator.applyVec (R := ctx.register.prod Reference) matrix
        (stateExpansion ctx (width + 1) sameWires Reference state reference 1) =
      actualExpansion ctx width sameWires base modulus index environment original Reference
        state reference (powerScalar ctx width base modulus index environment original))
    (bit : Fin 2) (input : Fin (2 ^ (width + 1))) (reference : Reference.Index)
    (canonical : input.val < N) :
    HilbertOperator.applyVec (R := ctx.register.prod Reference) matrix
      (wordKet ctx (width + 1) sameWires Reference bit input reference) =
      powerScalar ctx width base modulus index environment original •
        imageKet ctx (width + 1) sameWires Reference N positive fitted unit index bit input
          reference :=
    by
  let state := WordCarrier.physicalLabel (width + 1) (bit, input)
  have actualBounds := read_bounds (width := width + 1) readMod positive fitted
  have actualPositive := actualBounds.1
  have canonicalWord : (BitVec.ofFin input : BitVec (width + 1)).toNat < N := canonical
  have actualCanonical := read_lt readMod canonicalWord
  have ready := clean_ready (width + 1) (original.1.read modulus).toNat actualPositive
    (finTwoEquiv bit) (BitVec.ofFin input)
  have bound := clean_bound (width + 1) (original.1.read modulus).toNat (finTwoEquiv bit)
    (BitVec.ofFin input) (fun _ => actualCanonical)
  have vector := acted state reference ready bound
  have inputEq := word_input_data ctx (width + 1) sameWires Reference bit input reference
  have outputEq := selected_encoded_expansion_at ctx width sameWires base modulus index environment
    original N readMod positive fitted unit baseValue Reference bit input reference
    (powerScalar ctx width base modulus index environment original) canonical
  exact vector_transport (R := ctx.register.prod Reference) matrix inputEq vector outputEq

/-- On canonical source words, the same real Power record supplies both control images. -/
lemma power_word_ket
    (sameWires : (Physical.qubits (width + 1)).toQuantum.wires = ctx.quantumLayout.wires)
    (base : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (index : Nat) (environment : model.Environment)
    (original : Store ctx × model.HiddenState)
    (positive : 0 < (original.1.read modulus).toNat)
    (fitted : (original.1.read modulus).toNat ≤ 2 ^ (width + 1))
    (unit : (ZMod (original.1.read modulus).toNat)ˣ)
    (baseValue : (original.1.read base).toNat =
      (unit : ZMod (original.1.read modulus).toNat).val) :
    let child := Power.positiveActual (oracles := .empty) (services := .empty)
      (ctx := ctx)
      (Data := Physical.Registers (width + 1)) (encoding := Physical.encoding (width + 1))
      (width := width)
      (Physical.layout (width + 1)) (Physical.qubits (width + 1))
      sameWires base modulus index environment
    letI : Fintype child.1 := child.2.1
    ∀ outcome, child.2.2.operator original outcome = 0 ∨
      ∀ (Reference : Register) (bit : Fin 2) (input : Fin (2 ^ (width + 1)))
        (reference : Reference.Index), input.val < (original.1.read modulus).toNat →
      HilbertOperator.applyVec (R := ctx.register.prod Reference)
        (referenceLift (Local := ctx.register) Reference (child.2.2.operator original outcome))
        (wordKet ctx (width + 1) sameWires Reference bit input reference) =
      powerScalar ctx width base modulus index environment original •
        imageKet ctx (width + 1) sameWires Reference (original.1.read modulus).toNat positive
          fitted unit index bit input reference := by
  dsimp only
  let child := Power.positiveActual (oracles := .empty) (services := .empty)
      (ctx := ctx)
      (Data := Physical.Registers (width + 1)) (encoding := Physical.encoding (width + 1))
      (width := width)
    (Physical.layout (width + 1)) (Physical.qubits (width + 1))
    sameWires base modulus index environment
  let : Fintype child.1 := child.2.1
  intro outcome
  have actual := power_encoded_ket ctx width sameWires base modulus index environment
    original positive fitted outcome
  rcases actual with zero | acted
  · exact Or.inl zero
  · right
    intro Reference bit input reference canonical
    exact transport_word_at ctx width sameWires base modulus index environment original
      (original.1.read modulus).toNat rfl positive fitted unit baseValue Reference
      (referenceLift (Local := ctx.register) Reference (child.2.2.operator original outcome))
      (fun state reference ready bound => acted Reference state reference ready bound)
      bit input reference canonical



end
end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.EncodedPower
