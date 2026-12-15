/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Preparation.Stored

/-!
# Full stored parameter values after the actual paid copies

The modulus is retained as its complete widened word, including the capacity
boundary. The coefficient copy consumes the preceding copy's actual Store.
Fresh allocation proves that every original input avoids all frame keys;
the caller is not asked to provide a final-value or cleanliness certificate.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.Outer.Frame

noncomputable section

open Execution ClassicalWorkspace

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width rowCount : Nat}

private lemma stored_key_free {first second : Nat}
    (write : CWriteRef ctx (.unsignedWord first))
    (read : CWriteRef ctx (.unsignedWord second)) (different : write.key ≠ read.key) :
    write.key ∉ (ConstantWord.targetRead read).storageKeys :=
  fun member => different (List.mem_singleton.mp member)

/-- Every actual frame reference comes from the same allocated ten-cell family. -/
lemma ofCells_keyAt_mem (cells : Cells ctx (sharedShapes width rowCount))
    (distinct : cells.Distinct) (index : Fin 10) :
    (ofCells cells distinct).keyAt index ∈ cells.keys := by
  have keys : List.ofFn (ofCells cells distinct).keyAt = cells.keys := by
    cases cells with
    | cons product rest =>
      cases rest with
      | cons inverse rest =>
        cases rest with
        | cons temporary rest =>
          cases rest with
          | cons slope rest =>
            cases rest with
            | cons modulus rest =>
              cases rest with
              | cons zero rest =>
                cases rest with
                | cons one rest =>
                  cases rest with
                  | cons coefficient rest =>
                    cases rest with
                    | cons x rest =>
                      cases rest with
                      | cons y rest =>
                        cases rest
                        rfl
  rw [← keys]
  exact List.mem_ofFn.mpr ⟨index, rfl⟩

/-- Actual lexical allocation separates every original structural input from every frame cell. -/
lemma ofCells_input_avoids {outer : RuntimeCtx kind}
    (cells : Cells ctx (sharedShapes width rowCount)) (distinct : cells.Distinct)
    (transport : Transport outer ctx) (separated : cells.TransportSeparated transport)
    {shape : CShape} (input : CInputRef outer shape) (index : Fin 10) :
    (ofCells cells distinct).keyAt index ∉ (transport.liftInput input).storageKeys :=
  Cells.workspaceCells_transportSeparated_avoids_of_mem cells transport separated
    (ofCells_keyAt_mem cells distinct index) input

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  (frame : Frame ctx width rowCount)
  (modulus : CInputRef ctx (.unsignedWord (width + 1)))
  (coefficient : CInputRef ctx (.unsignedWord width))

/-- The complete returned Store is precisely the three actual chronological writes. -/
lemma initializationFromRecord_store (store : Store ctx) :
    (frame.initializationFromRecord (model := model) modulus coefficient store).1 =
      ((store.applyOp (frame.modulusCopy modulus)).applyOp
        (frame.coefficientCopy coefficient)).applyOp (ConstantWord.incrementOp frame.one) := rfl

/-- Every full structural read avoiding the three actual output keys is unchanged. -/
lemma initializationFromRecord_read_other (store : Store ctx) {shape : CShape}
    (input : CInputRef ctx shape) (modulusFree : frame.modulus.key ∉ input.storageKeys)
    (coefficientFree : frame.curveA.key ∉ input.storageKeys)
    (oneFree : frame.one.key ∉ input.storageKeys) :
    (frame.initializationFromRecord (model := model) modulus coefficient store).1.read input =
      store.read input := by
  rw [frame.initializationFromRecord_store]
  rw [Store.read_applyOp_of_not_mem_storageKeys _ (ConstantWord.incrementOp frame.one)
    input oneFree]
  rw [Store.read_applyOp_of_not_mem_storageKeys _ (frame.coefficientCopy coefficient)
    input coefficientFree]
  exact Store.read_applyOp_of_not_mem_storageKeys store (frame.modulusCopy modulus)
    input modulusFree

/-- The final p-cell contains the complete original p input, with no truncation or spec argument. -/
lemma initializationFromRecord_modulus (store : Store ctx) :
    (frame.initializationFromRecord (model := model) modulus coefficient store).1.read
      (ConstantWord.targetRead frame.modulus) = store.read modulus := by
  rw [frame.initializationFromRecord_store]
  rw [Store.read_applyOp_of_not_mem_storageKeys _ (ConstantWord.incrementOp frame.one)
    (ConstantWord.targetRead frame.modulus) (stored_key_free _ _ (by
      have separated := frame.keyAt_ne 6 4 (by decide)
      change frame.one.key ≠ frame.modulus.key at separated
      change frame.one.key ≠ frame.modulus.key
      exact separated))]
  rw [Store.read_applyOp_of_not_mem_storageKeys _ (frame.coefficientCopy coefficient)
    (ConstantWord.targetRead frame.modulus) (stored_key_free _ _ (by
      have separated := frame.keyAt_ne 7 4 (by decide)
      change frame.curveA.key ≠ frame.modulus.key at separated
      change frame.curveA.key ≠ frame.modulus.key
      exact separated))]
  exact Store.read_applyOp_output store (frame.modulusCopy modulus)

private lemma initializationFromRecord_coefficient (store : Store ctx)
    (inputFree : frame.modulus.key ∉ coefficient.storageKeys) :
    (frame.initializationFromRecord (model := model) modulus coefficient store).1.read
      (ConstantWord.targetRead frame.curveA) = store.read coefficient := by
  rw [frame.initializationFromRecord_store]
  rw [Store.read_applyOp_of_not_mem_storageKeys _ (ConstantWord.incrementOp frame.one)
    (ConstantWord.targetRead frame.curveA) (stored_key_free _ _ (by
      have separated := frame.keyAt_ne 6 7 (by decide)
      change frame.one.key ≠ frame.curveA.key at separated
      change frame.one.key ≠ frame.curveA.key
      exact separated))]
  exact (Store.read_applyOp_output (store.applyOp (frame.modulusCopy modulus))
    (frame.coefficientCopy coefficient)).trans
      (Store.read_applyOp_of_not_mem_storageKeys store (frame.modulusCopy modulus)
        coefficient inputFree)

/-- The same actual fresh frame supplies both complete input words without an alias premise. -/
lemma initializeFrom_allocated_values {outer : RuntimeCtx model.kind}
    (cells : Cells ctx (sharedShapes width rowCount)) (distinct : cells.Distinct)
    (transport : Transport outer ctx) (separated : cells.TransportSeparated transport)
    (modulus : CInputRef outer (.unsignedWord (width + 1)))
    (coefficient : CInputRef outer (.unsignedWord width)) (store : Store ctx) :
    let frame := ofCells cells distinct
    let returned := (frame.initializationFromRecord (model := model)
      (transport.liftInput modulus) (transport.liftInput coefficient) store).1
    returned.read (ConstantWord.targetRead frame.modulus) =
        store.read (transport.liftInput modulus) ∧
      returned.read (ConstantWord.targetRead frame.curveA) =
        store.read (transport.liftInput coefficient) := by
  refine ⟨initializationFromRecord_modulus _ _ _ store,
    initializationFromRecord_coefficient _ _ _ store ?_⟩
  exact ofCells_input_avoids cells distinct transport separated coefficient 4

/-- Fresh-frame loading preserves every complete original structural read. -/
lemma initializeFrom_allocated_read {outer : RuntimeCtx model.kind}
    (cells : Cells ctx (sharedShapes width rowCount)) (distinct : cells.Distinct)
    (transport : Transport outer ctx) (separated : cells.TransportSeparated transport)
    (modulus : CInputRef outer (.unsignedWord (width + 1)))
    (coefficient : CInputRef outer (.unsignedWord width)) (store : Store ctx)
    {shape : CShape} (input : CInputRef outer shape) :
    ((ofCells cells distinct).initializationFromRecord (model := model)
      (transport.liftInput modulus) (transport.liftInput coefficient) store).1.read
        (transport.liftInput input) = store.read (transport.liftInput input) := by
  apply initializationFromRecord_read_other
  · exact ofCells_input_avoids cells distinct transport separated input 4
  · exact ofCells_input_avoids cells distinct transport separated input 7
  · exact ofCells_input_avoids cells distinct transport separated input 6

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.Outer.Frame
