module
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Source.Rows
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Source.Index
import all
  QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Transport
import all
  QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Values

/-! # Actual scalar, operand and five-table reads with their full transport laws -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Window.Source
open Execution ClassicalWorkspace ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve
open ClassicalRoutines.Modular.NativePower ClassicalRoutines.EllipticCurve.WindowTables
noncomputable section
namespace Query.Sparse.Source

def divisionOperandShape (width : Nat) : CShape :=
  .product (.unsignedWord (width + 1))
    (.product (.unsignedWord width) (.product (.unsignedWord width)
      (.product (.unsignedWord width) (.product (.unsignedWord width) (.unsignedWord width)))))

def divisionOperands {kind : ProblemKind} {ctx : RuntimeCtx kind} {width rowCount : Nat}
    (frame : WindowTables.Outer.Frame ctx width rowCount) (row : Fin rowCount) :
    CInputRef ctx (divisionOperandShape width) :=
  .product (wordRead frame.modulus)
    (.product (.storage frame.zero.toCStorageRef)
      (.product (.storage frame.one.toCStorageRef)
        (.product (.storage frame.curveA.toCStorageRef)
          (.product (WindowTables.rowRead frame.x row) (WindowTables.rowRead frame.y row)))))

def divisionInputShape (width : Nat) : CShape :=
  .product (PointEquality.RawPointShape width) (divisionOperandShape width)

def divisionInputs {kind : ProblemKind} {ctx : RuntimeCtx kind} {width rowCount : Nat}
    (frame : WindowTables.Outer.Frame ctx width rowCount)
    (offset : CInputRef ctx (PointEquality.RawPointShape width)) (row : Fin rowCount) :
    CInputRef ctx (divisionInputShape width) :=
  .product offset (divisionOperands frame row)

def divisionOperandDomain {width : Nat} (curve : CurveSpec width)
    (point : ClassicalAlgorithms.EllipticCurve.Point curve)
    (value : CShape.Value (divisionOperandShape width)) : Prop :=
  value.first = .unsignedWord curve.field.extendedWord ∧
    value.second.first.toNat = 0 ∧ value.second.second.first.toNat = 1 ∧
    ((value.second.second.second.first.toNat : Nat) : ZMod curve.field.modulus) = curve.curve.a ∧
    WindowTables.CoordinateValue curve value.second.second.second.second.first
      value.second.second.second.second.second point

def divisionInputDomain {width scalarWidth : Nat} (witness : Input.Witness width scalarWidth)
    (point : ClassicalAlgorithms.EllipticCurve.Point witness.curve)
    (value : CShape.Value (divisionInputShape width)) : Prop :=
  rawOffsetDomain witness value.first ∧ divisionOperandDomain witness.curve point value.second

lemma divisionOperandDomain_of_reads {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {width rowCount : Nat} (curve : CurveSpec width)
    (point : ClassicalAlgorithms.EllipticCurve.Point curve)
    (frame : Outer.Frame ctx width rowCount) (row : Fin rowCount) (store : Store ctx)
    (modulus : store.read (wordRead frame.modulus) = .unsignedWord curve.field.extendedWord)
    (zero : (store.read (.storage frame.zero.toCStorageRef)).toNat = 0)
    (one : (store.read (.storage frame.one.toCStorageRef)).toNat = 1)
    (coefficient : ((store.read (.storage frame.curveA.toCStorageRef)).toNat :
      ZMod curve.field.modulus) = curve.curve.a)
    (base : CoordinateValue curve (store.read (rowRead frame.x row))
      (store.read (rowRead frame.y row)) point) :
    divisionOperandDomain curve point (store.read (divisionOperands frame row)) := by
  exact ⟨modulus, zero, one, coefficient, base⟩

lemma divisionInputDomain_of_reads {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {width scalarWidth rowCount : Nat} (witness : Input.Witness width scalarWidth)
    (point : ClassicalAlgorithms.EllipticCurve.Point witness.curve)
    (frame : Outer.Frame ctx width rowCount)
    (offset : CInputRef ctx (PointEquality.RawPointShape width)) (row : Fin rowCount)
    (store : Store ctx) (offsetValid : rawOffsetDomain witness (store.read offset))
    (operands : divisionOperandDomain witness.curve point
      (store.read (divisionOperands frame row))) :
    divisionInputDomain witness point (store.read (divisionInputs frame offset row)) := by
  exact ⟨offsetValid, operands⟩

lemma divisionOperands_liftInput {kind : ProblemKind} {outer inner : RuntimeCtx kind}
    {width rowCount : Nat} (frame : Outer.Frame outer width rowCount)
    (lift : Transport outer inner) (row : Fin rowCount) :
    lift.liftInput (divisionOperands frame row) = divisionOperands (frame.transport lift) row := by
  rfl

lemma divisionInputs_liftInput {kind : ProblemKind} {outer inner : RuntimeCtx kind}
    {width rowCount : Nat} (frame : Outer.Frame outer width rowCount)
    (lift : Transport outer inner) (offset : CInputRef outer (PointEquality.RawPointShape width))
    (row : Fin rowCount) :
    lift.liftInput (divisionInputs frame offset row) =
      divisionInputs (frame.transport lift) (lift.liftInput offset) row := by
  rfl

lemma divisionInputDomain_read_iff {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {width scalarWidth rowCount : Nat} (witness : Input.Witness width scalarWidth)
    (point : ClassicalAlgorithms.EllipticCurve.Point witness.curve)
    (frame : Outer.Frame ctx width rowCount)
    (offset : CInputRef ctx (PointEquality.RawPointShape width)) (row : Fin rowCount)
    (store : Store ctx) :
    divisionInputDomain witness point (store.read (divisionInputs frame offset row)) ↔
      rawOffsetDomain witness (store.read offset) ∧
      divisionOperandDomain witness.curve point (store.read (divisionOperands frame row)) := by
  rfl

lemma divisionOperandDomain_read_iff {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {width rowCount : Nat} (curve : CurveSpec width)
    (point : ClassicalAlgorithms.EllipticCurve.Point curve)
    (frame : Outer.Frame ctx width rowCount) (row : Fin rowCount) (store : Store ctx) :
    divisionOperandDomain curve point (store.read (divisionOperands frame row)) ↔
      store.read (wordRead frame.modulus) = .unsignedWord curve.field.extendedWord ∧
      (store.read (.storage frame.zero.toCStorageRef)).toNat = 0 ∧
      (store.read (.storage frame.one.toCStorageRef)).toNat = 1 ∧
      ((store.read (.storage frame.curveA.toCStorageRef)).toNat :
        ZMod curve.field.modulus) = curve.curve.a ∧
      CoordinateValue curve (store.read (rowRead frame.x row))
        (store.read (rowRead frame.y row)) point := by
  rfl

def divisionTableShape (width length : Nat) : CShape :=
  .fixedVector length (.fixedVector 5 (.unsignedWord width))

def divisionTableRead {kind : ProblemKind} {ctx : RuntimeCtx kind} {width length : Nat}
    (table : TableFrame ctx width length) : CInputRef ctx (divisionTableShape width length) :=
  .fixedVector fun row => .fixedVector fun column => rowRead (table.finishColumns column) row

def divisionTableDomain {width length : Nat} (curve : CurveSpec width)
    (point : ClassicalAlgorithms.EllipticCurve.Point curve)
    (value : CShape.Value (divisionTableShape width length)) : Prop :=
  ∀ row : Fin length, ∀ column : Fin 5,
    (value.get row).get column = pointFiveWords curve (row.val • point) column

lemma divisionTableDomain_read_iff {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {width length : Nat} (curve : CurveSpec width)
    (point : ClassicalAlgorithms.EllipticCurve.Point curve)
    (table : TableFrame ctx width length) (store : Store ctx) :
    divisionTableDomain curve point (store.read (divisionTableRead table)) ↔
      TableFrame.TableValue curve table point store := by
  rfl

lemma divisionTableRead_liftInput {kind : ProblemKind} {outer inner : RuntimeCtx kind}
    {width length : Nat} (table : TableFrame outer width length) (lift : Transport outer inner) :
    lift.liftInput (divisionTableRead table) = divisionTableRead (table.transport lift) := by
  change CInputRef.fixedVector (fun row => CInputRef.fixedVector (fun column =>
    lift.liftInput (rowRead (table.finishColumns column) row))) = _
  apply congrArg CInputRef.fixedVector
  funext row
  apply congrArg CInputRef.fixedVector
  funext column
  rw [TableFrame.transport_finishColumns]
  rfl

def divisionPostRead {kind : ProblemKind} {ctx : RuntimeCtx kind} {width length : Nat}
    (table : TableFrame ctx width length)
    (offset : CInputRef ctx (PointEquality.RawPointShape width)) :
    CInputRef ctx
      (.product (PointEquality.RawPointShape width) (divisionTableShape width length)) :=
  .product offset (divisionTableRead table)

def divisionPostDomain {width scalarWidth length : Nat}
    (witness : Input.Witness width scalarWidth)
    (point : ClassicalAlgorithms.EllipticCurve.Point witness.curve)
    (value : CShape.Value
      (.product (PointEquality.RawPointShape width) (divisionTableShape width length))) : Prop :=
  rawOffsetDomain witness value.first ∧ divisionTableDomain witness.curve point value.second

lemma divisionPostRead_liftInput {kind : ProblemKind} {outer inner : RuntimeCtx kind}
    {width length : Nat} (table : TableFrame outer width length) (lift : Transport outer inner)
    (offset : CInputRef outer (PointEquality.RawPointShape width)) :
    lift.liftInput (divisionPostRead table offset) =
      divisionPostRead (table.transport lift) (lift.liftInput offset) := by
  change CInputRef.product (lift.liftInput offset)
    (lift.liftInput (divisionTableRead table)) = _
  rw [divisionTableRead_liftInput]
  rfl

lemma divisionPostDomain_read_iff {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {width scalarWidth length : Nat} (witness : Input.Witness width scalarWidth)
    (point : ClassicalAlgorithms.EllipticCurve.Point witness.curve)
    (table : TableFrame ctx width length)
    (offset : CInputRef ctx (PointEquality.RawPointShape width)) (store : Store ctx) :
    divisionPostDomain witness point (store.read (divisionPostRead table offset)) ↔
      rawOffsetDomain witness (store.read offset) ∧
        TableFrame.TableValue witness.curve table point store := by
  rfl

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
