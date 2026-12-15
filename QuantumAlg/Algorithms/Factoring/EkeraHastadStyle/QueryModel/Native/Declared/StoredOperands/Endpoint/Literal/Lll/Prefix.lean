/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.LLL.Input.Program.Resources.Budget
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Input.WideBasis.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Basis.Program.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Basis.RowLoading.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Terminal.Program.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Target.Wide.Program.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Target.Point.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Target.Centering.Resources
import all QuantumAlg.Components.Classical.Word.PowerOfTwo.Scale.Resources
import all QuantumAlg.Components.Classical.Word.PowerOfTwo.Resources
import all QuantumAlg.Components.Classical.Word.Split.Resources
import all QuantumAlg.Components.Classical.TerminalDecode.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.PoolMax

/-! # Literal native bounds for the paid source, basis and target setup -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution ClassicalRoutines

noncomputable section

variable (oracles : OracleModel)

private def literalDecode (high low : Nat) : ResourcePool (recoveryLiteralModel oracles) :=
  let execution := recoveryLiteralModel oracles
  let measured := high + low
  ResourcePool.scale measured
    (ResourcePool.singleton (model := execution)
        (.classicalOperation (.wordUnary .shiftLeft measured)) +
      ResourcePool.singleton (model := execution)
        (.classicalOperation (.wordUnary .increment measured))) +
    (ResourcePool.singleton (model := execution) (.classicalOperation (.wordUnary .copy measured)) +
      (ResourcePool.singleton (model := execution)
          (.classicalOperation (.wordResize measured low)) +
        (ResourcePool.scale low (ResourcePool.singleton (model := execution)
          (.classicalOperation (.wordUnary .shiftRight measured))) +
        ResourcePool.singleton (model := execution)
          (.classicalOperation (.wordResize measured high)))))

private lemma decode_eq (N : Nat) :
    BatchMachine.eventEnvelope (model := recoveryLiteralModel oracles) N =
      literalDecode oracles (tradeoffBits N + shortLogBits N) (tradeoffBits N) := by
  unfold BatchMachine.eventEnvelope BatchMachine.copySplitTrace Word.Split.splitTrace
    Word.Split.shiftTrace literalDecode
  simp only [ResourcePool.ofList_append, ResourcePool.ofList_replicate]
  all_goals rfl

private def literalPowerWord (width count : Nat) : ResourcePool (recoveryLiteralModel oracles) :=
  ResourcePool.ofList (model := recoveryLiteralModel oracles)
    [.classicalOperation (.wordBinary .bitXor width),
      .classicalOperation (.wordUnary .increment width)] +
  ResourcePool.scale count (ResourcePool.singleton (model := recoveryLiteralModel oracles)
    (.classicalOperation (.wordUnary .shiftLeft width)))

private lemma powerWord_eq (width count : Nat) :
    ResourcePool.ofList
      (Word.PowerOfTwo.powerTrace (model := recoveryLiteralModel oracles) width count) =
      literalPowerWord oracles width count := by
  unfold Word.PowerOfTwo.powerTrace Word.PowerOfTwo.shiftTrace literalPowerWord
  rw [ResourcePool.ofList_append, ResourcePool.ofList_replicate]
  rfl

private def literalBasis (high width : Nat) : ResourcePool (recoveryLiteralModel oracles) :=
  let rowResize := ResourcePool.singleton (model := recoveryLiteralModel oracles)
    (.classicalOperation (.wordResize high width))
  let lower := literalPowerWord oracles width high
  (rowResize + (rowResize + literalPowerWord oracles width 0)) + (lower + lower)

private lemma basis_eq (N width : Nat) :
    LatticeBasis.basisEventEnvelope (model := recoveryLiteralModel oracles) N
      (shortLogBits N) (tradeoffBits N) width =
      literalBasis oracles (tradeoffBits N + shortLogBits N) width := by
  unfold LatticeBasis.basisEventEnvelope LatticeBasis.basisTrace LatticeBasis.powerRowsTrace
    LatticeLoading.firstRowTrace literalBasis
  simp only [ResourcePool.ofList_append, powerWord_eq]
  all_goals rfl

private def literalScalePreimage (source width count : Nat) :
    ResourcePool (recoveryLiteralModel oracles) :=
  ResourcePool.singleton (model := recoveryLiteralModel oracles)
    (.classicalOperation (.wordResize source width)) +
    ResourcePool.scale count (ResourcePool.singleton (model := recoveryLiteralModel oracles)
      (.classicalOperation (.wordUnary .shiftLeft width)))

private lemma scalePreimage_eq (source width count : Nat) :
    ResourcePool.ofList
      (Word.PowerOfTwo.Scale.scaleTrace (model := recoveryLiteralModel oracles)
        source width count) =
      literalScalePreimage oracles source width count := by
  unfold Word.PowerOfTwo.Scale.scaleTrace Word.PowerOfTwo.shiftTrace literalScalePreimage
  rw [ResourcePool.ofList_append, ResourcePool.ofList_replicate]
  all_goals rfl

private def literalCenteredCoordinate (width : Nat) : ResourcePool (recoveryLiteralModel oracles) :=
  let execution := recoveryLiteralModel oracles
  ResourcePool.ofList (model := execution)
    [.classicalOperation (.wordBinary .bitXor width),
      .classicalOperation (.wordBinary .equal width),
      .classicalOperation (.wordUnary .copy width),
      .classicalOperation (.wordUnary .shiftRight width),
      .classicalOperation (.wordBinary .lessThan width)] +
    (ResourcePool.singleton (model := execution) (.classicalOperation (.wordBinary .sub width)) +
      ResourcePool.ofList (model := execution)
        [.classicalOperation (.wordUnary .complement width),
          .classicalOperation (.wordUnary .increment width)])

private lemma center_eq (width : Nat) :
    LatticeTarget.eventEnvelope (model := recoveryLiteralModel oracles) width =
      literalCenteredCoordinate oracles width := rfl

private def literalWideTarget (m ell width : Nat) : ResourcePool (recoveryLiteralModel oracles) :=
  let scale := literalScalePreimage oracles ell width m
  let centered := literalCenteredCoordinate oracles width
  (scale + scale) + (centered + centered)

private lemma wideTarget_eq (m ell width : Nat) :
    LatticeWideTargetMachine.eventEnvelope (model := recoveryLiteralModel oracles) m ell width =
      literalWideTarget oracles m ell width := by
  unfold LatticeWideTargetMachine.eventEnvelope LatticeWideTargetMachine.preimagesTrace
    LatticeTargetPoint.eventEnvelope literalWideTarget
  rw [ResourcePool.ofList_append, scalePreimage_eq, center_eq]

/-- Eq keeps both real recorded exponent decoders, basis rows and both centered targets. -/
lemma decodeTarget_eq_literal (N : Nat) :
    let m := shortLogBits N
    let ell := tradeoffBits N
    let width := LatticeWideLllMachine.Width N
    let decoded := literalDecode oracles (ell + m) ell
    LatticeWideLllMachine.decodeTargetEventEnvelope (model := recoveryLiteralModel oracles) N =
      ((decoded + decoded) + literalBasis oracles (ell + m) width) +
        literalWideTarget oracles m ell width := by
  dsimp only
  unfold LatticeWideLllMachine.decodeTargetEventEnvelope
    LatticeWideInitializationPrefix.eventEnvelope
  rw [decode_eq, basis_eq, wideTarget_eq]

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
