/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Input.References
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Scan

/-!
# Bounded point search from the complete classical input

One native word copy loads the supplied modulus into a fresh writable cell.
The scan reads the coefficient and both complete points directly from the
same input record. Only the two public capacities and actual storage references
construct this program; curve and subgroup certificates are absent from it.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Scan.Input

open Execution ClassicalWorkspace

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width capacity outputWidth : Nat}

/-- The copied modulus remains live for the complete point scan. -/
def modulusShapes (width : Nat) : List CShape := [.unsignedWord (width + 1)]

/-- The actual supplied modulus is loaded by one width-indexed native instruction. -/
def loadOp (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (modulus : CWriteRef ctx (.unsignedWord (width + 1))) :
    ClassicalOp (.unsignedWord (width + 1)) (.unsignedWord (width + 1)) ctx ctx :=
  .wordUnary .copy (width + 1) ctx (EllipticCurve.Input.modulusRef input) modulus

/-- Paid modulus loading precedes the existing scan on the supplied point operands. -/
def body (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth))) : Circuit model ctx ctx :=
  .seq (BitWord.instruction (execution := model) (loadOp input modulus))
    (Scan.into capacity modulus (EllipticCurve.Input.coefficientARef input)
      (EllipticCurve.Input.generatorRef input) (EllipticCurve.Input.targetRef input) output)

/-- Fresh lexical storage makes the borrowed modulus usable by the paid arithmetic program. -/
def into (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth))) : Circuit model ctx ctx :=
  withCells ctx (modulusShapes width) fun cells _ transport _ =>
    body (transport.liftInput input) cells.head.ref (transport.liftWrite output)

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Scan.Input
