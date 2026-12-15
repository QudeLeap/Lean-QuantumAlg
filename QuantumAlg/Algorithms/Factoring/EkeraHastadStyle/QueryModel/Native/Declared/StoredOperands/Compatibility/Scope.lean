/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.Normalize
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Scope
import all QuantumAlg.Components.Classical.ConstantWord.Circuit

/-! # Scope the actual normalization and original query on the caller's bank -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution Execution.ClassicalWorkspace ClassicalRoutines

noncomputable section

/-- Distinct cells hold the public modulus, actual division and normalized generator. -/
private abbrev normalizationShapes (N : Nat) : List CShape :=
  [.unsignedWord (arithmeticBits N + 1),
    .product (.unsignedWord (modulusBits N)) (.unsignedWord (arithmeticBits N + 1)),
    .unsignedWord (modulusBits N)]

variable {inner : RuntimeCtx .quantum} {N : Nat}
    (cells : Cells inner (normalizationShapes N))

private def modulusCell : CWriteRef inner (.unsignedWord (arithmeticBits N + 1)) :=
  (cellAt cells 0).ref

private def divisionCell : CWriteRef inner
    (.product (.unsignedWord (modulusBits N)) (.unsignedWord (arithmeticBits N + 1))) :=
  (cellAt cells 1).ref

private def generatorCell : CWriteRef inner (.unsignedWord (modulusBits N)) :=
  (cellAt cells 2).ref

private def normalizedInput (parameter : CInputRef inner (ParameterShape N)) :
    CInputRef inner (ParameterShape N) :=
  .product (.storage (generatorCell cells).toCStorageRef) (.second parameter)

private def modulusInput : CInputRef inner (.unsignedWord (arithmeticBits N + 1)) :=
  .storage (modulusCell cells).toCStorageRef

/-- Materialize the public modulus and normalize the original raw value before the same stage. -/
def normalizedStageBody
    (wires : (layout N).wires = inner.quantumLayout.wires)
    (parameter : CInputRef inner (ParameterShape N)) : Circuit (model N) inner inner :=
  (ConstantWord.circuit (model := model N) (modulusCell cells) N).seq
    ((normalizeGenerator (model := model N) (.first parameter)
      (modulusInput cells) (divisionCell cells) (generatorCell cells)).seq
      (scopedStage wires (modulusInput cells) (normalizedInput cells parameter)))

/-- Paid normalization and operand arithmetic release every private cell. -/
def normalizedStage {outer : RuntimeCtx .quantum}
    (wires : (layout N).wires = outer.quantumLayout.wires)
    (parameter : CInputRef outer (ParameterShape N)) : Circuit (model N) outer outer :=
  withCellsWithQuantumWires (model := model N) outer (normalizationShapes N)
    (fun cells _ lift _ same _ => normalizedStageBody cells
      (wires.trans (quantumLayout_wires_of_quantumWires same)) (lift.liftInput parameter))

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
