/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source
public import QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Layout
public import QuantumAlg.Components.Classical.Model.BitWord
public import QuantumAlg.Components.GateModel.Algorithm
public import QuantumAlg.Core.Base.Model
public import QuantumAlg.Primitives.ShortDLP.Oracle.Declared
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Placement
import all QuantumAlg.Components.Classical.Model.BitWord.Placement
import all QuantumAlg.Core.Execution.Measurement.Sequence


/-!
# Original declared EH bank, model and actual physical input/output

Both finite executions use the same declared oracle, initial qubits, finite
measurement cells and paid bit packing. The oracle application is supplied
by the corresponding actual execution.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared

open Execution

noncomputable section

/-- All runtime parameter values use one fixed group-query and bit-word model. -/
public abbrev model (N : Nat) : ExecutionModel :=
  .quantum AlgorithmGate.model
    (ShortDLP.declaredModel N (Native.parameters N)) BitWord.model .empty

/-- The original residue encoding supplies semantics only at execution. -/
public def sourceEnvironment {N : Nat} (input : Input N) : (model N).Environment :=
  ⟨ShortDLP.declaredInterpretation (Native.encoding input), ()⟩

/-- Empty classical service interpretation leaves only the quantum source condition. -/
lemma sourceEnvironment_eq_of_quantum {N : Nat} (input : Input N)
    (actual : (model N).Environment)
    (same : actual.quantum = ShortDLP.declaredInterpretation (Native.encoding input)) :
    actual = sourceEnvironment input := by
  cases actual with
  | mk quantum classical =>
      cases same
      cases classical
      rfl

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)

/-- Allocate the original-width bank with actual zero preparation. -/
def prepare : Circuit (model N) base (Native.bankContext base noQuantum N) :=
  .prepareZero base base.canonicalFreshKey (Native.layout N) base.canonicalFreshKey_fresh
    (Native.allocationDisjoint base noQuantum N)

/-- Allocate the same finite result cells and one packed output cell. -/
def allocate : Circuit (model N) (Native.bankContext base noQuantum N)
    (Native.context base noQuantum N) :=
  .seq (MeasurementCells.allocate (model := model N)
    (Native.bankContext base noQuantum N) 2
    (measurementBits N))
    (Circuit.retain (model := model N) (Native.cellsContext base noQuantum N)
      (Native.cellsContext base noQuantum N).canonicalFreshKey
      (.bits (measurementBits N))
      (Native.cellsContext base noQuantum N).canonicalFreshKey_fresh)

/-- One exponent wire writes to its own live finite cell. -/
def readout (index : Fin (measurementBits N)) :
    ZReadout (Native.context base noQuantum N) where
  wire := Native.wireEquiv N (Native.nativeOracle_context_wires base noQuantum N)
    ⟨index.val, by
      have bound := index.isLt
      change index.val < ShortDLP.firstBits (Native.parameters N) +
        (Native.parameters N).ell at bound
      unfold ShortDLP.totalQubits
      omega⟩
  output := by
    rw [Native.nativeOracle_context_qubits N
      (Native.nativeOracle_context_wires base noQuantum N)]
    exact Native.cells base noQuantum N index

/-- Actual Z readouts follow the two original exponent-register positions. -/
def readouts : List (ZReadout (Native.context base noQuantum N)) :=
  List.ofFn (readout base noQuantum N)

/-- The original finite bits are packed by one declared classical operation. -/
def packing : ClassicalOp (.fixedVector (measurementBits N) (.finite 2))
    (.bits (measurementBits N)) (Native.context base noQuantum N)
    (Native.context base noQuantum N) :=
  .packFiniteBits (measurementBits N) (Native.context base noQuantum N)
    (.fixedVector fun index =>
      .storage (Native.cells base noQuantum N index).toCStorageRef)
    (Native.resultRef base noQuantum N)


end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared
