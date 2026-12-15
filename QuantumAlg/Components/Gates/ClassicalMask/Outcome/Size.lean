/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Gates.ClassicalMask.Outcome.Partition
public import QuantumAlg.Components.Gates.ClassicalMask.Partition.Size
import all QuantumAlg.Components.Gates.ClassicalMask.Outcome.Partition
import all QuantumAlg.Components.Gates.ClassicalMask.Outcome.Leaves
import all QuantumAlg.Components.Gates.ClassicalMask.Partition.Size

/-!
# Linear static size of direct binary-outcome correction

Each actual outcome contributes one fixed two-arm selector and one parallel
node. The spectator identity, embedding, and owned-layout scope also count.
The empty-width circuit retains those three structural nodes.
-/

namespace QuantumAlg.Gate.ClassicalMask

noncomputable section

/-- All stored arms and both placement wrappers give exactly six nodes per target plus three. -/
public lemma outcomeCorrection_size {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (output : Fin width → CWriteRef ctx (.finite 2))
    (distinct : Function.Injective (fun index => (output index).key))
    (oracles : OracleModel) (operations : ClassicalOpModel) (services : ClassicalOracleModel) :
    (outcomeCorrection target output distinct oracles operations services).size = 6 * width + 3 :=
      by
  simpa only [outcomeCorrection, outcomeLeaves_length] using
    maskPartition_code_size target.sliceView (outcomeLeaves target output)
      (outcomeFrame target output) (outcomePartition_covers target output distinct)
      oracles operations services

end

end QuantumAlg.Gate.ClassicalMask
