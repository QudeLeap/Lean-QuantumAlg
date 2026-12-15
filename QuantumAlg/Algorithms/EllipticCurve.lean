/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Results

public import QuantumAlg.Algorithms.EllipticCurve.Resources.Results

public import QuantumAlg.Init
public import QuantumAlg.Algorithms.EllipticCurve.DLP
public import QuantumAlg.Algorithms.EllipticCurve.P256
public import QuantumAlg.Algorithms.EllipticCurve.Example.Endpoint

/-!
# Elliptic-curve algorithm endpoints

This module exports generic ECDLP, the fixed-prime algorithm with a fresh random offset
per attempt, its P-256 specialization and a concrete small-curve example.
-/
