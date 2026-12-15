/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Trial.Setup
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Frame
import all QuantumAlg.Algorithms.Factoring.RSA.Recycling.ClassicalFrame.Allocation
import all QuantumAlg.Core.Execution.Classical.Retained.Cells
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Source.Context

/-!
# The reusable measured RSA frame and the original chronological batch destinations

Four real retained operands are allocated once before the original batch
frame. All batches reuse the same measured bank and refresh those operands
from their own actual source. The caller's modulus keeps its original key
through both classical retention and the single bank allocation.
-/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

noncomputable section

open Execution EkeraHastadStyle.Canonical
open ShortDLP.CompiledMAU.Recycling.Measured

/-- The measured worker and classical prefix execute in the same native model. -/
abbrev Model := ShortDLP.CompiledMAU.Recycling.model

/-- Only the four shared operands are added before the existing batch frame. -/
def operandShapes (N : Nat) : List CShape :=
  [.unsignedWord (arithmeticBits N), .unsignedWord (arithmeticBits N + 1),
    .canonicalResidue (arithmeticBits N), .unsignedWord (arithmeticBits N)]

abbrev operandContext (base : RuntimeCtx .quantum) (N : Nat) :=
  RetainedCells.context base (operandShapes N)

/-- Exactly the four real allocated cells, in their stated shape order. -/
def operands (base : RuntimeCtx .quantum) (N : Nat) : Trial.Cells (operandContext base N) N :=
  match RetainedCells.references base (operandShapes N) with
  | .cons generator (.cons exponent (.cons encoded (.cons target .nil))) =>
      ⟨generator.ref, exponent.ref, encoded.ref, target.ref⟩

section BatchFrame

variable [configuration : Configuration]

/-- Original indexed result rows over the once-allocated shared input cells. -/
abbrev callerContext (base : RuntimeCtx .quantum) (N count : Nat) :=
  Recycling.ClassicalFrame.context (operandContext base N) N count

/-- Native retention initializes storage before any sampler, register or recovery event. -/
def allocate (base : RuntimeCtx .quantum) (N count : Nat) :
    Circuit Model base (callerContext base N count) :=
  (RetainedCells.allocate (model := Model) base (operandShapes N)).seq
    (Recycling.ClassicalFrame.allocate (operandContext base N) N count)

lemma caller_noQuantum (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
    (N count : Nat) : (callerContext base N count).quantumWires = [] :=
  Recycling.ClassicalFrame.frameNoQuantum (operandContext base N)
    ((RetainedCells.context_quantumWires base (operandShapes N)).trans noQuantum) N count

/-- The one measured arithmetic bank above all original retained batch cells. -/
abbrev bankContext (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
    (N count : Nat) :=
  context (callerContext base N count) (caller_noQuantum base noQuantum N count)
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N)

/-- Every batch uses the same actual operand cells through their existing writable transport. -/
def frameCells (base : RuntimeCtx .quantum) (N count : Nat) :
    Trial.Cells (callerContext base N count) N :=
  let cells := operands base N
  ⟨Recycling.ClassicalFrame.liftWrite N count cells.generator,
    Recycling.ClassicalFrame.liftWrite N count cells.exponent,
    Recycling.ClassicalFrame.liftWrite N count cells.encodedGenerator,
    Recycling.ClassicalFrame.liftWrite N count cells.target⟩

/-- Borrowed input transport does not load or copy a mathematical modulus. -/
def frameModulus {base : RuntimeCtx .quantum} (N count : Nat)
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1))) :
    CInputRef (callerContext base N count) (.unsignedWord (arithmeticBits N + 1)) :=
  Recycling.ClassicalFrame.liftInput N count
    ((RetainedCells.transport base (operandShapes N)).liftInput modulus)

/-- Writable references keep their key below the sole measured bank. -/
def bankWrite {base : RuntimeCtx .quantum} (noQuantum : base.quantumWires = [])
    (N count : Nat) {shape : CShape} (ref : CWriteRef (callerContext base N count) shape) :
    CWriteRef (bankContext base noQuantum N count) shape :=
  (parentTransport (callerContext base N count) (caller_noQuantum base noQuantum N count)
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N)).liftWrite ref

/-- The original input is observed under the same bank placement as the physical member. -/
def bankInput {base : RuntimeCtx .quantum} (noQuantum : base.quantumWires = [])
    (N count : Nat) {shape : CShape} (ref : CInputRef (callerContext base N count) shape) :
    CInputRef (bankContext base noQuantum N count) shape :=
  (parentTransport (callerContext base N count) (caller_noQuantum base noQuantum N count)
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N)).liftInput ref

/-- Classical setup in an already live bank updates exactly the common operand frame. -/
def bankCells (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N count : Nat) :
    Trial.Cells (bankContext base noQuantum N count) N :=
  let cells := frameCells base N count
  ⟨bankWrite noQuantum N count cells.generator, bankWrite noQuantum N count cells.exponent,
    bankWrite noQuantum N count cells.encodedGenerator, bankWrite noQuantum N count cells.target⟩

lemma allocation_trace (base : RuntimeCtx .quantum) (N count : Nat)
    (path : (allocate base N count).Path) : (allocate base N count).eventTrace path = [] := by
  change (RetainedCells.allocate (model := Model) base (operandShapes N)).eventTrace path.1 ++
    (Recycling.ClassicalFrame.allocate (operandContext base N) N count).eventTrace path.2 = []
  simp only [RetainedCells.allocate_eventTrace,
    Recycling.ClassicalFrame.rsaRecyclingFrame_allocate_trace, List.nil_append]

end BatchFrame

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
