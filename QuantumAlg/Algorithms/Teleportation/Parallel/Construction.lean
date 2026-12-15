/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Teleportation.Parallel.Native.Words
public import QuantumAlg.Algorithms.Teleportation.Parallel.Feedback.Program
public import QuantumAlg.Core.Algorithm.Problem
public import QuantumAlg.Core.Execution.Measurement.Sequence
import all QuantumAlg.Algorithms.Teleportation.Parallel.Native.Words
import all QuantumAlg.Algorithms.Teleportation.Parallel.Feedback.Program
import all QuantumAlg.Core.Execution.Output

/-!
# Measured teleportation with two fixed parallel feedback banks

Alice's original native word and all actual measurements retain their order.
The two fixed banks read those same stored results and apply X before Z on
Bob's supplied systems. Both banks run in parallel across physical triples,
and the complete original final frame is retained, including the empty bank.
-/

namespace QuantumAlg.QuantumTeleportation.Parallel

noncomputable section

open Execution

/-- The unique actual program retains the original prefix and two fixed feedback banks. -/
public def code (count : Nat) : Circuit model (context count) (context count) false :=
  .seq (.unitary (onContext count (aliceWord count)))
    (.seq (Circuit.measurementSequence (readouts count))
      (Feedback.code count .empty .empty .empty))

/-- Complete output retains every measured system, Bob system, and actual written result. -/
public def algorithm (count : Nat) :
    Algorithm model (context count) (context count) (resultShape count) false where
  run := { code := code count, output := Output.all (context count) (.read (resultInput count)) }

end

end QuantumAlg.QuantumTeleportation.Parallel
