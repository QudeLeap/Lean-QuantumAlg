/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Values
import all QuantumAlg.Core.Execution.Classical.Workspace.Transport.Store
import all QuantumAlg.Core.Execution.Classical.Workspace.Transport.Read

/-!
# The same table references inside actual nested workspace scopes

Structural transport keeps every original array, work word, protected read and
storage key. The complete table values are read from the actual restricted
caller Store; no new value, support or inverse-domain field enters the frame.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables

open Execution ClassicalWorkspace ClassicalAlgorithms.EllipticCurve
noncomputable section

variable {kind : ProblemKind} {outer inner : RuntimeCtx kind} {width length : Nat}

/-- Lift the five original writable arrays, preserving their distinct physical keys. -/
def Arrays.transport (arrays : Arrays outer width length) (lift : Transport outer inner) :
    Arrays inner width length where
  x := lift.liftWrite arrays.x
  y := lift.liftWrite arrays.y
  c := lift.liftWrite arrays.c
  d := lift.liftWrite arrays.d
  e := lift.liftWrite arrays.e
  distinct := by simpa only [Transport.liftWrite_key] using arrays.distinct

/-- Lift the same four work words without changing their identities or contents. -/
def Work.transport (work : Work outer width) (lift : Transport outer inner) : Work inner width where
  product := lift.liftWrite work.product
  inverse := lift.liftWrite work.inverse
  temporary := lift.liftWrite work.temporary
  slope := lift.liftWrite work.slope
  distinct := by simpa only [Transport.liftWrite_key] using work.distinct

/-- The actual outer table frame is retained inside the later feedback allocation. -/
def TableFrame.transport (frame : TableFrame outer width length) (lift : Transport outer inner) :
    TableFrame inner width length where
  arrays := frame.arrays.transport lift
  work := frame.work.transport lift
  modulus := lift.liftWrite frame.modulus
  zero := lift.liftInput frame.zero
  one := lift.liftInput frame.one
  curveA := lift.liftInput frame.curveA
  baseX := lift.liftInput frame.baseX
  baseY := lift.liftInput frame.baseY
  protectedReads := by
    intro input member key present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    all_goals
      simpa only [Arrays.transport, Work.transport, Transport.liftWrite_key,
        Transport.liftInput_storageKeys] using
        frame.protectedReads _ (by simp) key (by
          simpa only [Arrays.transport, Work.transport, Transport.liftWrite_key] using present)

namespace TableFrame

/-- Every independent finished column retains its original writable reference. -/
lemma transport_finishColumns (frame : TableFrame outer width length)
    (lift : Transport outer inner) (column : Fin 5) :
    (frame.transport lift).finishColumns column = lift.liftWrite (frame.finishColumns column) := by
  fin_cases column <;> rfl

/-- Actual transported reads carry all rows and all five canonical field columns. -/
lemma TableValue.transport (curve : CurveSpec width)
    (frame : TableFrame outer width length)
    (point : Point curve) (lift : Transport outer inner)
    (before : Store outer) (after : Store inner)
    (values : TableValue curve frame point before) (reads : lift.ReadsAs before after) :
    TableValue curve (frame.transport lift) point after := by
  intro row column
  rw [transport_finishColumns]
  change after.read (lift.liftInput (rowRead (frame.finishColumns column) row)) = _
  exact (reads (rowRead (frame.finishColumns column) row)).trans (values row column)

/-- Restricting the actual inner Store supplies the transported original table values. -/
lemma TableValue.transport_restrict (curve : CurveSpec width)
    (frame : TableFrame outer width length)
    (point : Point curve) (lift : Transport outer inner) (after : Store inner)
    (values : TableValue curve frame point (lift.restrict after)) :
    TableValue curve (frame.transport lift) point after :=
  TableValue.transport curve frame point lift (lift.restrict after) after values
    (lift.workspaceTransport_restrict_readsAs after)

end TableFrame
end
end QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables
