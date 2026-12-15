/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Preparation.Placement
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Exposure
import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Shared.Program

/-! # The original floor recovery reads its order from the live caller Store -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace ClassicalRoutines.FiniteCyclicDLP
open RawRecovery.Native

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {sourceWidth width : Nat}

private def floorOrderSeed (source : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : PreparationRefs ctx width) : Circuit model ctx ctx :=
  (BitWord.instruction (execution := model) (ClassicalOp.wordResize sourceWidth (width + 1)
    ctx source refs.modulusWide)).seq (scaleSeed (model := model) refs.denominator)

private def floorCheckedExposureBody (left negatedRight : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (success : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width))
    (inverseSuccess : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord width))
    (reconstruction : CWriteRef ctx .bit) : Circuit model ctx ctx :=
  (ClassicalRoutines.NumberTheory.Checked.Native.Shared.withCheckedInverse
    (model := model) left modulus success inverse).seq
    (withSelectedExposure (model := model) (.product left (.product negatedRight
      (scaleRead inverse))) modulus (scaleRead success) inverseSuccess candidate reconstruction)

private def floorCheckedExposure (refs : PreparationRefs ctx width)
    (inverseSuccess : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord width))
    (reconstruction : CWriteRef ctx .bit) : Circuit model ctx ctx :=
  withCells ctx (checkedResultShapes width) fun cells _ transport _ =>
    floorCheckedExposureBody (model := model) (transport.liftInput (scaleRead refs.left))
      (transport.liftInput (scaleRead refs.negatedRight))
      (transport.liftInput (scaleRead refs.modulusWide))
      (checkedSuccessCell cells) (checkedInverseCell cells)
      (transport.liftWrite inverseSuccess) (transport.liftWrite candidate)
      (transport.liftWrite reconstruction)

/-- The original decode and both floor scalings surround the paid order resize and denominator. -/
private def floorPreparation (source : CInputRef ctx (.unsignedWord sourceWidth))
    (sample : CInputRef ctx (.fixedVector (width + width) (.finite 2)))
    (refs : PreparationRefs ctx width) : Circuit model ctx ctx :=
  ((preparationDecode (model := model) sample refs).seq
    (floorOrderSeed (model := model) source refs)).seq
    (preparationScaleFinalize (model := model) refs)

/-- Use the original thirteen preparation cells and the actual stored-order checked inverse. -/
def floorIntoCells (source : CInputRef ctx (.unsignedWord sourceWidth))
    (sample : CInputRef ctx (.fixedVector (width + width) (.finite 2)))
    (inverseSuccess : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord width))
    (reconstruction : CWriteRef ctx .bit) : Circuit model ctx ctx :=
  withCells (model := model) ctx (preparationShapes width) fun cells _ transport _ =>
    let refs := preparationRefs cells
    (floorPreparation (model := model) (transport.liftInput source)
      (transport.liftInput sample) refs).seq
    (floorCheckedExposure (model := model) refs
      (transport.liftWrite inverseSuccess) (transport.liftWrite candidate)
      (transport.liftWrite reconstruction))

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
