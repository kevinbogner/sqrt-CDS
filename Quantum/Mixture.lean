import Quantum.Diagonal
import Quantum.LossTensor

/-! # A direct sum with a uniform classical label -/
namespace QuantumCDS
noncomputable section
open Matrix Real Finset
open scoped BigOperators

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  [Nonempty K]

def mix (P : K → Matrix I I ℂ) : Matrix (I × K) (I × K) ℂ :=
  (Fintype.card K : ℂ)⁻¹ • blockDiagonal P

lemma mix_frame {P : K → Matrix I I ℂ} {p : K → I → ℝ} (h : ∀ k, Frame (P k) (p k)) :
    Frame (mix P) (fun z => p z.2 z.1 / (Fintype.card K : ℝ)) := by
  choose U hu hv he using fun k => (h k).gram
  refine ⟨⟨blockDiagonal U, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    simp only [hu]
    exact blockDiagonal_one
  · rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    simp only [hv]
    exact blockDiagonal_one
  · have hd : Loss.D (fun z : I × K => p z.2 z.1 / (Fintype.card K : ℝ)) =
        (Fintype.card K : ℂ)⁻¹ • blockDiagonal (fun k => Loss.D (p k)) := by
      unfold Loss.D
      rw [blockDiagonal_diagonal,← diagonal_smul]
      congr 1
      funext i
      simp [div_eq_mul_inv,mul_comm]
    unfold mix
    rw [hd, Matrix.mul_smul,Matrix.smul_mul, blockDiagonal_conjTranspose,
      ← blockDiagonal_mul, ← blockDiagonal_mul]
    simp_rw [← he]
  · intro i
    exact div_nonneg ((h _).nn _) (by positivity)
  · rw [Fintype.sum_prod_type_right]
    simp only [← sum_div, (h _).sum,sum_const,card_univ,nsmul_eq_mul]
    field_simp

lemma mix_density {P : K → Matrix I I ℂ} (h : ∀ k, density (P k)) :
    density (mix P) := (mix_frame fun k => (h k).frame).density

lemma mix_bound {P : K → Matrix I I ℂ} (h : ∀ k, density (P k))
    {b : ℝ} (hb : ∀ k, boundedSpectrum (P k) b) : boundedSpectrum (mix P) b := by
  apply (mix_frame fun k => (h k).frame).bounded
  rintro ⟨i,k⟩
  rw [Fintype.card_prod,Nat.cast_mul,mul_assoc,mul_div_cancel₀ _ (by positivity)]
  exact (hb k).eigen (h k).1 i

lemma mix_deficit {P : K → Matrix I I ℂ} (h : ∀ k, density (P k)) :
    deficit (mix P) = 𝔼 k, deficit (P k) := by
  rw [(mix_frame fun k => (h k).frame).deficit, Fintype.sum_prod_type_right,
    Fintype.expect_eq_sum_div_card,sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [(h k).deficit_eq,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.card_prod,Nat.cast_mul,mul_assoc (Fintype.card I : ℝ),
    mul_div_cancel₀ _ (by positivity),div_mul_eq_mul_div]

omit [Nonempty K] in
lemma mix_nuclear (P R : K → Matrix I I ℂ) :
    nuclear (mix P - mix R) = 𝔼 k, nuclear (P k - R k) := by
  rw [mix,mix,← smul_sub,← blockDiagonal_sub,nuclear_smul,nuclear_blockDiagonal,
    norm_inv,Complex.norm_natCast,Fintype.expect_eq_sum_div_card,inv_mul_eq_div]
  rfl

end
end QuantumCDS
