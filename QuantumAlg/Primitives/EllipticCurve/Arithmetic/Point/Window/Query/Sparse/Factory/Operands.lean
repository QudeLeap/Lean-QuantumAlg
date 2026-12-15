module
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Reads
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Division

/-! # Original Input.valid derives the actual paid Factory scalar and row operands -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Window.Source
open EncodedBit
open Execution ClassicalWorkspace ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve
open ClassicalRoutines.Modular.NativePower ClassicalRoutines.EllipticCurve.WindowTables
noncomputable section
namespace Query.Sparse.Source

lemma factory_division_input_domain (base : RuntimeCtx .quantum)
    (width scalarWidth baseCount : Nat) (empty : base.quantumWires = [])
    (services : ClassicalOracleModel) (witness : Input.Witness width scalarWidth)
    (input : CInputRef base (Input.shape width scalarWidth))
    (environment : (StoredWordInput.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History))
    (validInput : ∀ entry, 0 < (state.block entry).mass → Input.valid witness (entry.1.read input))
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (second : Bool) (index : Fin (baseCount + 1)) :
    let frame := Factory.Prepared.tableFrame base width scalarWidth baseCount empty
    ∀ returned, 0 < (((Factory.Prepared.code base width scalarWidth baseCount empty services
      input).execute environment Reference state).block returned).mass →
      divisionInputDomain witness (signedRowPoint witness second index)
        (returned.1.read (divisionInputs frame
          (Factory.Prepared.offsetRead base width scalarWidth baseCount empty)
          (signedRowIndex second index))) := by
  intro frame returned positive
  have offset := Division.factory_original_offset base width scalarWidth baseCount empty services
    witness input environment Reference state validInput large returned positive
  have metadata := Division.factory_original_tables base width scalarWidth baseCount empty services
    witness input environment Reference state validInput large returned positive
  change rawOffsetDomain witness
    (returned.1.read (Factory.Prepared.offsetRead base width scalarWidth baseCount empty)) ∧
    divisionOperandDomain witness.curve (signedRowPoint witness second index)
      (returned.1.read (divisionOperands frame (signedRowIndex second index)))
  refine ⟨offset, ?_⟩
  have baseValue : CoordinateValue witness.curve
      (returned.1.read (rowRead frame.x (signedRowIndex second index)))
      (returned.1.read (rowRead frame.y (signedRowIndex second index)))
      (signedRowPoint witness second index) := by
    cases second with
    | false => exact metadata.2.1 index
    | true => exact metadata.2.2 index
  exact divisionOperandDomain_of_reads witness.curve (signedRowPoint witness second index) frame
    (signedRowIndex second index) returned.1 metadata.1.modulus metadata.1.zero metadata.1.one
    metadata.1.curveA baseValue

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
