/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Program
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Reads
import all
  QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime.Preparation
import all
  QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Frame.Retained

import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Key.Shape

/-! # The original table operands have keys distinct from the sampled offset. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Sampling.Recovery

open Execution ClassicalWorkspace Query.Sparse.Source
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
open ClassicalRoutines.Modular.NativePower

noncomputable section

private lemma original_factory_frame_avoids_offset
    (base : RuntimeCtx .quantum) (width scalarWidth count : Nat)
    (empty : base.quantumWires = []) :
    List.Disjoint (List.ofFn (Factory.Prepared.tableFrame base width scalarWidth count empty).keyAt)
      (Factory.Prepared.offsetRead base width scalarWidth count empty).storageKeys := by
  let initial := SmallOrder.Prefix.post base scalarWidth
  let beforeTables := OffsetPoint.Runtime.resultCtx initial width
  let raw : CInputRef beforeTables (PointEquality.RawPointShape width) :=
    .storage (OffsetPoint.Runtime.resultRef initial width).toCStorageRef
  let lift := Factory.Prepared.transport base width scalarWidth count empty
  let frame := SmallOrder.Preparation.tableFrame base width scalarWidth count
  let offset := SmallOrder.Preparation.offsetRead base width scalarWidth count
  have avoids : List.Disjoint (List.ofFn frame.keyAt) offset.storageKeys :=
    @retained_table_keys_avoid_old_read beforeTables width count _ raw
  exact lifted_paid_keys_disjoint lift frame offset avoids

end

end Sampling.Recovery
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
