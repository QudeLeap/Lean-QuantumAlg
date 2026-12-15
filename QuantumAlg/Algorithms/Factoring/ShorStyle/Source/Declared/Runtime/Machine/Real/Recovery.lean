/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Parameters
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Verification
import all QuantumAlg.Algorithms.Factoring.ShorStyle.FactorRecovery.HalfOrder.GCD.Adjacent
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Construction
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Construction
import all QuantumAlg.Components.Classical.NumberTheory.GCD.Construction
import all QuantumAlg.Components.Classical.ConstantWord.Circuit

/-!
# Actual stored-input factor recovery and paid verification at public capacity

The original runtime modulus and the actual sampled base feed order recovery,
half-order powering and the adjacent GCD checks. Every even-modulus, early
factor, or GCD candidate passes both the native range and divisibility tests
before returning a factor. Positive even recovered orders select one fixed
branch. The original left-first priority is preserved.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRecovery

open Execution ClassicalRoutines

noncomputable section

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width : Nat}

/-- Caller places the runtime inputs and every actual recovery or verification destination. -/
structure Refs (ctx : RuntimeCtx kind) (width : Nat) where
  modulus : CInputRef ctx (.unsignedWord (width + 1))
  parameter : CInputRef ctx (ParameterShape width)
  phase : CInputRef ctx (.bits (2 * width))
  base : CWriteRef ctx (.canonicalResidue width)
  order : CWriteRef ctx (.option (.unsignedWord (2 * width + 1)))
  expandedOrder : CWriteRef ctx (.product .bit (.unsignedWord (2 * width + 1)))
  zeroOrder : CWriteRef ctx (.unsignedWord (2 * width + 1))
  halfOrder : CWriteRef ctx (.unsignedWord (2 * width + 1))
  halfPower : CWriteRef ctx (.unsignedWord width)
  adjacent : CWriteRef ctx (.unsignedWord (width + 1))
  candidate : CWriteRef ctx (.unsignedWord (width + 1))
  zero : CWriteRef ctx (.unsignedWord (width + 1))
  one : CWriteRef ctx (.unsignedWord (width + 1))
  accepted : CWriteRef ctx .bit
  acceptedRole : accepted.toCStorageRef.role = .workspace
  upper : CWriteRef ctx .bit
  division : CWriteRef ctx (.product (.unsignedWord (width + 1)) (.unsignedWord (width + 1)))
  divisionRole : division.toCStorageRef.role = .workspace
  resultWord : CWriteRef ctx (.unsignedWord width)
  output : CWriteRef ctx (.option (.unsignedWord width))

private abbrev read {shape : CShape} (cell : CWriteRef ctx shape) : CInputRef ctx shape :=
  .storage cell.toCStorageRef

private abbrev orderWidth (width : Nat) := 2 * width + 1

/-- The verifier compares and divides the same original stored modulus and candidate. -/
def verification (refs : Refs ctx width) : PaidVerification.Refs ctx (width + 1) where
  range :=
    { candidate := read refs.candidate, one := read refs.one, modulus := refs.modulus
      lower := refs.accepted, upper := refs.upper }
  division := refs.division
  divisionRole := refs.divisionRole
  zero := read refs.zero
  lowerRole := refs.acceptedRole

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}

private def clearWord {n : Nat} (cell : CWriteRef ctx (.unsignedWord n)) :=
  ClassicalOp.wordBinary .bitXor n ctx (.product (read cell) (read cell)) cell

private def clear {n : Nat} (cell : CWriteRef ctx (.unsignedWord n)) : Circuit model ctx ctx :=
  BitWord.instruction (clearWord cell)

private def clearAcceptedOp (refs : Refs ctx width) :=
  ClassicalOp.bit .xor ctx (.product (read refs.accepted) (read refs.accepted)) refs.accepted

private def clearAccepted (refs : Refs ctx width) : Circuit model ctx ctx :=
  BitWord.instruction (clearAcceptedOp refs)

private def packResult (refs : Refs ctx width) :=
  ClassicalOp.packOption ctx (.product (read refs.accepted) (read refs.resultWord)) refs.output

private def pack (refs : Refs ctx width) : Circuit model ctx ctx :=
  BitWord.instruction (packResult refs)

private def reject (refs : Refs ctx width) : Circuit model ctx ctx :=
  .seq (clearAccepted refs) (pack refs)

private def resizeResult (refs : Refs ctx width) :=
  ClassicalOp.wordResize (width + 1) width ctx (read refs.candidate) refs.resultWord

private def packVerified (refs : Refs ctx width) : Circuit model ctx ctx :=
  .seq (BitWord.instruction (resizeResult refs)) (pack refs)

private def verifyAndPack (refs : Refs ctx width) : Circuit model ctx ctx :=
  .seq (PaidVerification.code (verification refs)) (packVerified refs)

/-- The native GCD reads the paid adjacent word and the original extended modulus. -/
def adjacentGCD (refs : Refs ctx width) (successor : Bool) : Circuit model ctx ctx :=
  .seq (FactorRecovery.NativeAdjacentWord.code successor (read refs.halfPower) refs.adjacent)
    (.seq (clear refs.candidate) (NumberTheory.GCD.lexicalBody
      (.product (read refs.adjacent) refs.modulus) refs.candidate))

private def halveOrder (refs : Refs ctx width) :=
  ClassicalOp.wordUnary .shiftRight (orderWidth width) ctx
    (.second (read refs.expandedOrder)) refs.halfOrder

/-- One paid half-order shift followed by native power of the actual stored base. -/
def powerPrefix (refs : Refs ctx width) : Circuit model ctx ctx :=
  .seq (BitWord.instruction (halveOrder refs))
    (Modular.NativePower.Runtime.into refs.modulus (read refs.base)
      (read refs.halfOrder) refs.halfPower)

/-- The first actually verified candidate wins, and only rejection runs the right GCD. -/
def selectFactor (refs : Refs ctx width) : Circuit model ctx ctx :=
  .seq (adjacentGCD refs false)
    (.seq (PaidVerification.code (verification refs))
      (.ifBit (read refs.accepted) (packVerified refs)
        (.seq (adjacentGCD refs true) (verifyAndPack refs))))

/-- Original positive-even-order reduction, with real paid left and right verification. -/
def halfOrder (refs : Refs ctx width) : Circuit model ctx ctx :=
  .seq (powerPrefix refs) (selectFactor refs)

private def orderEven (refs : Refs ctx width) :=
  ClassicalOp.bit .not ctx
    (.wordBitGet (.second (read refs.expandedOrder)) (Fin.last (2 * width))) refs.accepted

private def orderPositive (refs : Refs ctx width) :=
  ClassicalOp.wordBinary .lessThan (orderWidth width) ctx
    (.product (read refs.zeroOrder) (.second (read refs.expandedOrder))) refs.upper

private def orderPositiveEven (refs : Refs ctx width) :=
  ClassicalOp.bit .and ctx (.product (read refs.accepted) (read refs.upper)) refs.accepted

private def orderPresent (refs : Refs ctx width) :=
  ClassicalOp.bit .and ctx
    (.product (read refs.accepted) (.first (read refs.expandedOrder))) refs.accepted

/-- The five actual instructions materialize the accepted positive-even-order flag. -/
def checkOrder (refs : Refs ctx width) : Circuit model ctx ctx :=
  .seq (clear refs.zeroOrder)
    (.seq (BitWord.instruction (orderEven refs))
      (.seq (BitWord.instruction (orderPositive refs))
        (.seq (BitWord.instruction (orderPositiveEven refs))
          (BitWord.instruction (orderPresent refs)))))

/-- A valid order tag and paid positive/even checks select the fixed half-order branch. -/
def guardOrder (refs : Refs ctx width) : Circuit model ctx ctx :=
  .seq (checkOrder refs) (.ifBit (read refs.accepted) (halfOrder refs) (reject refs))

private def packBase (refs : Refs ctx width) :=
  ClassicalOp.packCanonicalResidue width ctx (.first refs.parameter) refs.base

private def unpackOrder (refs : Refs ctx width) :=
  ClassicalOp.unpackOption ctx (read refs.order) refs.expandedOrder

/-- Paid continued fractions read the actual modulus, base and phase, then unpack the result. -/
def orderPrefix (refs : Refs ctx width) : Circuit model ctx ctx :=
  .seq (BitWord.instruction (packBase refs))
    (.seq (OrderRecovery.Native.Runtime.into refs.modulus (read refs.base) refs.phase refs.order)
      (BitWord.instruction (unpackOrder refs)))

/-- The actual recovered option drives the fixed positive-even-order test. -/
def recoveredOrder (refs : Refs ctx width) : Circuit model ctx ctx :=
  .seq (orderPrefix refs) (guardOrder refs)

private def loadEarly (refs : Refs ctx width) :=
  ClassicalOp.wordResize width (width + 1) ctx
    (.second (.second refs.parameter)) refs.candidate

private def early (refs : Refs ctx width) : Circuit model ctx ctx :=
  .seq (BitWord.instruction (loadEarly refs)) (verifyAndPack refs)

private def even (refs : Refs ctx width) : Circuit model ctx ctx :=
  .seq (ConstantWord.circuit refs.candidate 2) (verifyAndPack refs)

private def oddBranch (refs : Refs ctx width) : Circuit model ctx ctx :=
  .ifBit (.first (.second refs.parameter)) (early refs) (recoveredOrder refs)

private def dispatch (refs : Refs ctx width) : Circuit model ctx ctx :=
  .ifBit (.wordBitGet refs.modulus (Fin.last width)) (oddBranch refs) (even refs)

/-- The original branch priorities dispatch on actual stored values at the supplied capacity. -/
def code (refs : Refs ctx width) : Circuit model ctx ctx :=
  .seq (clear refs.zero)
    (.seq (ConstantWord.circuit refs.one 1) (dispatch refs))

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRecovery
