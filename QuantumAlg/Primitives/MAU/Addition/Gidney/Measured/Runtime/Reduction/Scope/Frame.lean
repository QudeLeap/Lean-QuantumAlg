/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Agreement
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Syntax.Storage.Workspace
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum
import all QuantumAlg.Core.Execution.Classical.Workspace.Cells.Index.Keys

/-!
# Actual scratch and measured-record storage for a runtime modular row

The lexical allocator supplies two real words, one test bit and the original
finite measurement record cells. All input/write separation follows from that
allocation, including both complete original input references. No arithmetic
result or action certificate is supplied by a caller.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction.Scope

noncomputable section

open Execution ClassicalWorkspace

/-- The actual three scratch cells precede the reused chronological measurement bank. -/
def shapes (width : Nat) : List CShape :=
  .unsignedWord width :: .unsignedWord width :: .bit ::
    List.ofFn (fun _ : Fin (width - 2) => CShape.finite 2)

/-- The three writable scratch references are the allocator's actual first three cells. -/
def scratch {ctx : RuntimeCtx .quantum} {width : Nat} (cells : Cells ctx (shapes width)) :
    Scratch ctx width where
  threshold := cells.head.ref
  negative := cells.tail.head.ref
  isZero := cells.tail.tail.head.ref

/-- The same actual cells hold both adders' measurement outcomes in chronological order. -/
def recordCells {ctx : RuntimeCtx .quantum} {width : Nat} (cells : Cells ctx (shapes width)) :
    Cells ctx (List.ofFn fun _ : Fin (width - 2) => CShape.finite 2) := cells.tail.tail.tail

lemma recordCells_distinct {ctx : RuntimeCtx .quantum} {width : Nat}
    (cells : Cells ctx (shapes width)) (distinct : cells.Distinct) :
    (recordCells cells).Distinct := by
  cases cells with
  | cons threshold rest =>
      cases rest with
      | cons negative rest =>
          cases rest with
          | cons flag records => exact distinct.2.2.2

/-- The bank's distinctness is derived from the real allocator, never supplied by the caller. -/
def bank {ctx : RuntimeCtx .quantum} {width : Nat}
    (cells : Cells ctx (shapes width)) (distinct : cells.Distinct) :
    RecordBank ctx (width - 2) :=
  RecordBank.ofWorkspace (recordCells cells) (recordCells_distinct cells distinct)

/-- Every output cell is separate from every original structural read by allocation freshness. -/
lemma bank_avoids {outer inner : RuntimeCtx .quantum} {width : Nat} {shape : CShape}
    (cells : Cells inner (shapes width)) (distinct : cells.Distinct)
    (transport : Transport outer inner) (separated : cells.TransportSeparated transport)
    (input : CInputRef outer shape) (index : Fin (width - 2)) :
    ((bank cells distinct).output index).key ∉ (transport.liftInput input).storageKeys := by
  have member := workspaceCells_refAt_key_mem_keys
    (fun _ : Fin (width - 2) => CShape.finite 2) (recordCells cells) index
  have recordsSeparated : (recordCells cells).TransportSeparated transport := by
    cases cells with
    | cons threshold rest =>
        cases rest with
        | cons negative rest =>
            cases rest with
            | cons flag records => exact separated.2.2.2
  exact Cells.workspaceCells_transportSeparated_avoids_of_mem
    (recordCells cells) transport recordsSeparated member input

/-- Actual cell freshness discharges every internal modular-row separation requirement. -/
lemma separated {outer inner : RuntimeCtx .quantum} {width : Nat}
    (cells : Cells inner (shapes width)) (distinct : cells.Distinct)
    (transport : Transport outer inner) (fresh : cells.TransportSeparated transport)
    (modulus offset : CInputRef outer (.unsignedWord width)) :
    Separated (transport.liftInput modulus) (transport.liftInput offset)
      (scratch cells) (bank cells distinct).output := by
  cases cells with
  | cons threshold rest =>
      cases rest with
      | cons negative rest =>
          cases rest with
          | cons flag records =>
              refine {
                negative_source := fresh.2.1 offset
                flag_source := fresh.2.2.1 offset
                negative_threshold := distinct.1.1
                flag_threshold := distinct.1.2.1
                negative_flag := Ne.symm distinct.2.1.1
                output_source := bank_avoids _ distinct transport fresh offset
                output_negative := ?_
                threshold_source := fresh.1 offset
                threshold_modulus := fresh.1 modulus
                negative_modulus := fresh.2.1 modulus
                flag_modulus := fresh.2.2.1 modulus
                output_modulus := bank_avoids _ distinct transport fresh modulus }
              intro index same
              have excluded := Cells.workspaceCells_avoidsKey_not_mem_keys
                records negative.ref.key distinct.2.1.2
              apply excluded
              have sameKey : (refAt (fun _ : Fin (width - 2) => CShape.finite 2)
                  records index).key = negative.ref.key := same
              exact sameKey ▸ workspaceCells_refAt_key_mem_keys
                (fun _ : Fin (width - 2) => CShape.finite 2) records index

/-- The actual scope contains precisely three scratch cells and the retained finite bank. -/
lemma shapes_length (width : Nat) : (shapes width).length = width - 2 + 3 := by
  simp only [shapes, List.length_cons, List.length_ofFn]

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction.Scope
