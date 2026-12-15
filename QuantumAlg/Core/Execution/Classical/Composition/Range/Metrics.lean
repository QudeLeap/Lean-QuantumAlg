/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Composition.Range.Charge
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Induction

/-! # A serial path metric with zero empty and lexical workspace cost -/

namespace QuantumAlg.Circuit

open Execution

/-- Native event counts, classical event weight and quantum duration share these composition
laws. -/
structure PathMetric (model : ExecutionModel) where
  /-- Metric of the actual selected path. -/
  charge : {pre post : RuntimeCtx model.kind} →
    (code : Circuit model pre post true) → code.Path → Nat
  /-- The finite sequence's empty circuit has zero charge. -/
  empty : ∀ {ctx : RuntimeCtx model.kind} (path : (Circuit.id (model := model)
    (allowAllocation := true) ctx).Path), charge (Circuit.id ctx) path = 0
  /-- Every serial layer adds the two real path charges. -/
  serial : ∀ {pre middle post : RuntimeCtx model.kind}
    (left : Circuit model pre middle true) (right : Circuit model middle post true)
    (path : (left.seq right).Path),
    charge (left.seq right) path = charge left path.1 + charge right path.2
  /-- Allocating an empty classical cell adds no instruction charge. -/
  workspace : ∀ (ctx : RuntimeCtx model.kind) (key : StorageKey) (shape : CShape)
    (fresh : key ∉ ctx.keys)
    (body : Circuit model (ctx.addWorkspace key shape fresh) (ctx.addWorkspace key shape fresh))
    (path : (Circuit.workspace ctx key shape fresh body).Path),
    charge (Circuit.workspace ctx key shape fresh body) path = charge body path

namespace PathMetric

variable {model : ExecutionModel} (metric : PathMetric model)

/-- Repeated native paths are summed using the selected circuit indexes. -/
lemma forRange_le {ctx : RuntimeCtx model.kind} (body : Circuit model ctx ctx true)
    (budget : Nat) (bound : ∀ path, metric.charge body path ≤ budget)
    (count : Nat) (path : (Circuit.forRange count fun _ => body).Path) :
    metric.charge (Circuit.forRange count fun _ => body) path ≤ count * budget :=
  Circuit.forRange_charge_le body (fun code selected => metric.charge code selected) budget
    metric.empty metric.serial bound count path

end PathMetric

end QuantumAlg.Circuit
