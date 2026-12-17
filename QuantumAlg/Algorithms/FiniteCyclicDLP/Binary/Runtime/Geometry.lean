/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Encoding
public import QuantumAlg.Primitives.FiniteCyclicDLP.Order.Oracle
public import QuantumAlg.Components.Classical.Model.BitWord
public import QuantumAlg.Components.Classical.Oracle.FiniteGroup
public import QuantumAlg.Components.GateModel.Algorithm.Ratio
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Oracle
import all QuantumAlg.Primitives.FiniteCyclicDLP.Order.Oracle
import all QuantumAlg.Components.Classical.Model.BitWord
import all QuantumAlg.Components.Classical.Oracle.FiniteGroup
import all QuantumAlg.Components.GateModel.Algorithm.Ratio
import all QuantumAlg.Core.Execution.Store.Read

/-! # Public geometry and the actual borrowed finite-cyclic query inputs -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

/-- Only these public widths can select the stored program. -/
public structure Geometry where
  /-- Bit width used for the group workspace. -/
  orderWidth : Nat
  /-- Width of each of the two phase registers. -/
  phaseWidth : Nat
  deriving DecidableEq

/-- Total qubits in the phase registers and group workspace. -/
public def Geometry.qubitCount (geometry : Geometry) : Nat :=
  geometry.phaseWidth + geometry.phaseWidth + geometry.orderWidth

private abbrev Geometry.exponentLayout (geometry : Geometry) :
    QuantumLayout (geometry.phaseWidth + geometry.phaseWidth) :=
  (QuantumSignature.qubits _).canonicalPlacement.layout

private def Geometry.workspaceShift (geometry : Geometry) : Nat ↪ Nat where
  toFun position := geometry.phaseWidth + geometry.phaseWidth + position
  inj' := fun _ _ same => Nat.add_left_cancel same

private abbrev Geometry.workspaceLayout (geometry : Geometry) :
    QuantumLayout geometry.orderWidth :=
  (QuantumSignature.qubits geometry.orderWidth).canonicalPlacement.layout.relabel
    geometry.workspaceShift

private lemma Geometry.layout_disjoint (geometry : Geometry) :
    List.Disjoint geometry.exponentLayout.identities geometry.workspaceLayout.identities := by
  apply List.disjoint_left.mpr
  intro identity inExponent inWorkspace
  obtain ⟨exponent, exponentSame⟩ := List.mem_ofFn.mp inExponent
  obtain ⟨workspace, workspaceSame⟩ := List.mem_ofFn.mp inWorkspace
  change exponent.val = identity at exponentSame
  change geometry.phaseWidth + geometry.phaseWidth + workspace.val = identity at workspaceSame
  omega

/-- The original physical placements use only the exposed phase and group widths. -/
public def Geometry.layout (geometry : Geometry) : QuantumLayout geometry.qubitCount :=
  QuantumLayout.append geometry.exponentLayout geometry.workspaceLayout geometry.layout_disjoint

/-- The declaration grants the same one binary quantum query on this width. -/
@[expose, implicit_reducible]
public def Geometry.oracleModel (geometry : Geometry) : OracleModel where
  Query := Unit
  Coordinate := OrderOracle.Coordinate
  coordinateDecidableEq := inferInstance
  signature _ := geometry.layout.signature
  coordinate _ := .ux

universe u

variable {G : Type u} [Group G]

/-- Extract the already reviewed register geometry of the original source instance. -/
@[expose] public def Geometry.ofProblem (source : KnownOrderProblem G) : Geometry :=
  ⟨groupWidth source, OrderPreparation.width source⟩

lemma Geometry.ofProblem_layout (source : KnownOrderProblem G) :
    (Geometry.ofProblem source).layout = Oracle.layout source :=
  rfl

lemma Geometry.ofProblem_oracleModel (source : KnownOrderProblem G) :
    (Geometry.ofProblem source).oracleModel = Oracle.model source :=
  rfl

variable [Fintype G]

/-- The classical service keeps the original ambient group grant. -/
public abbrev Geometry.model (geometry : Geometry) (G : Type u) [Group G] [Fintype G] :
    ExecutionModel :=
  .quantum (AlgorithmGate.Ratio.model 1 (geometry.orderWidth + 1)) geometry.oracleModel
    BitWord.model (ClassicalFiniteGroupOracle.model G)

/-- Put the existing quantum interpretation and the actual ambient finite-group service into the
fixed language determined by the public geometry. -/
public def sourceEnvironment (geometry : Geometry) (source : KnownOrderProblem G)
    (same : Geometry.ofProblem source = geometry) : (geometry.model G).Environment where
  quantum := cast (congrArg OracleModel.Interpretation
    ((Geometry.ofProblem_oracleModel source).symm.trans
      (congrArg Geometry.oracleModel same))) (Oracle.interpretation source)
  classical := ClassicalFiniteGroupOracle.interpretation G

/-- Caller-supplied values use separate typed references. The order word has room for powers
of two. Both group operands use the declaration's existing finite label codec. -/
structure Inputs (geometry : Geometry) (G : Type u) [Group G] [Fintype G]
    (ctx : RuntimeCtx .quantum) where
  order : CInputRef ctx (.unsignedWord (geometry.orderWidth + 1))
  generator : CInputRef ctx (.finite (ClassicalFiniteGroupOracle.cardinality G))
  target : CInputRef ctx (.finite (ClassicalFiniteGroupOracle.cardinality G))

variable {geometry : Geometry} {ctx : RuntimeCtx .quantum}

/-- Match the actual borrowed caller values with the original interpreted problem. -/
structure Inputs.Matches (inputs : Inputs geometry G ctx) (store : Store ctx)
    (source : KnownOrderProblem G) : Prop where
  geometry_eq : Geometry.ofProblem source = geometry
  order_eq : (store.read inputs.order).toNat = source.order
  generator_eq : store.read inputs.generator =
    .finite (ClassicalFiniteGroupOracle.encode G source.generator)
  target_eq : store.read inputs.target =
    .finite (ClassicalFiniteGroupOracle.encode G source.target)

/-- One same-capacity stored program accepts the geometry of both orders six and seven. -/
lemma geometry_six_seven :
    (⟨Nat.clog 2 6, Nat.clog 2 (12 * 6)⟩ : Geometry) = ⟨3, 7⟩ ∧
    (⟨Nat.clog 2 7, Nat.clog 2 (12 * 7)⟩ : Geometry) = ⟨3, 7⟩ := by
  decide

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
