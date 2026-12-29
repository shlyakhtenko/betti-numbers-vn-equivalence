import CStarAbsorption.CAAPToVectorAAP
import CStarAbsorption.TraceLeftMultiplication

/-! The actual faithful trace-GNS AAP consequence of norm-CAAP. -/
namespace CStarAbsorption
open scoped ComplexOrder
variable {C : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

noncomputable def faithfulGNSAlgebra (τ : FaithfulTracialState C) (P : StarSubalgebra ℂ C) :=
  (operatorBicommutant (P.map (traceHilbertRepresentation τ))).toStarSubalgebra

noncomputable def faithfulGNSAmbient (τ : FaithfulTracialState C) :=
  (operatorBicommutant (traceHilbertRepresentation τ).range).toStarSubalgebra

def FaithfulGNSAAP (τ : FaithfulTracialState C) (P Q : StarSubalgebra ℂ C) : Prop :=
  RelativeVectorAAP (traceHilbertInclusion (faithfulTraceOfState τ) 1)
    (faithfulGNSAmbient τ) (faithfulGNSAlgebra τ P) (faithfulGNSAlgebra τ Q)

def FaithfulGNSAAPWithImplementation (τ : FaithfulTracialState C)
    (P Q E : StarSubalgebra ℂ C) : Prop :=
  RelativeVectorAAPWithImplementation (traceHilbertInclusion (faithfulTraceOfState τ) 1)
    (faithfulGNSAmbient τ) (faithfulGNSAlgebra τ P) (faithfulGNSAlgebra τ Q)
    (faithfulGNSAlgebra τ E)

theorem faithfulGNSAAP_of_caap (τ : FaithfulTracialState C) (P Q : StarSubalgebra ℂ C)
    (h : RelativeNormCAAP τ.positiveMap P Q) : FaithfulGNSAAP τ P Q := by
  exact relativeNormCAAP_gns_passage τ.positiveMap (traceHilbertRepresentation τ)
    (traceHilbertInclusion (faithfulTraceOfState τ) 1)
    (traceHilbertRepresentation_cyclic τ) (traceHilbertRepresentation_state τ) P Q h

theorem faithfulGNSAAPWithImplementation_of_caap (τ : FaithfulTracialState C)
    (P Q E : StarSubalgebra ℂ C) (h : RelativeNormCAAPWithImplementation τ.positiveMap P Q E) :
    FaithfulGNSAAPWithImplementation τ P Q E := by
  exact relativeNormCAAPWithImplementation_gns_passage τ.positiveMap (traceHilbertRepresentation τ)
    (traceHilbertInclusion (faithfulTraceOfState τ) 1)
    (traceHilbertRepresentation_cyclic τ) (traceHilbertRepresentation_state τ) P Q E h

end CStarAbsorption
