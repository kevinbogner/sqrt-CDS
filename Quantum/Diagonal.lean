import Quantum.Deficit
import Quantum.LossBasic

/-! # Densities expressed in a supplied eigenbasis -/
namespace QuantumCDS
open Matrix Finset Real
open scoped ComplexOrder
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

structure Frame (P : Matrix I I ℂ) (p : I → ℝ) : Prop where
  gram : ∃ U : Matrix I I ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ P = U * Loss.D p * Uᴴ
  nn : ∀ i, 0 ≤ p i
  sum : ∑ i, p i = 1

variable {P : Matrix I I ℂ} {p : I → ℝ}

lemma density.frame (h : density P) : Frame P h.1.isHermitian.eigenvalues := by
  refine ⟨⟨h.1.isHermitian.eigenvectorUnitary, Unitary.coe_star_mul_self _,
    Unitary.coe_mul_star_self _,?_⟩, h.1.eigenvalues_nonneg,spectrum_sum h.1 h.2⟩
  have he := h.1.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at he
  exact he

lemma Frame.positive (h : Frame P p) : P.PosSemidef := by
  obtain ⟨U,_,_,rfl⟩ := h.gram
  exact (PosSemidef.diagonal (fun i => by exact_mod_cast h.nn i : ∀ i, (0:ℂ) ≤ (p i : ℂ))
    ).mul_mul_conjTranspose_same U

lemma Frame.density (h : Frame P p) : density P := by
  refine ⟨h.positive,?_⟩
  obtain ⟨U,hU,_,he⟩ := h.gram
  rw [he, trace_mul_comm, ← mul_assoc, hU, one_mul, Loss.D, trace_diagonal,
    ← Complex.ofReal_sum,h.sum, Complex.ofReal_one]

lemma Frame.sums (h : Frame P p) (f : ℝ → ℝ) :
    ∑ i, f (h.positive.isHermitian.eigenvalues i) = ∑ i, f (p i) := by
  obtain ⟨U,hU,_,he⟩ := h.gram
  have hr := h.positive.isHermitian.roots_charpoly_eq_eigenvalues
  have hc : P.charpoly = (Loss.D p).charpoly := by
    rw [he,charpoly_mul_comm,← mul_assoc,hU,one_mul]
  rw [hc, Loss.D,charpoly_diagonal,Polynomial.roots_prod] at hr
  · simp only [Polynomial.roots_X_sub_C,Multiset.bind_singleton] at hr
    have hh := congrArg (fun m : Multiset ℂ => (m.map fun z => f z.re).sum) hr
    simp only [Multiset.map_map] at hh
    exact hh.symm
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

lemma Frame.entropy (h : Frame P p) :
    entropy P = ∑ i, p i * (-logb 2 (p i)) := by
  rw [entropy_eq h.positive]
  exact h.sums (fun a => a * (-logb 2 a))

lemma Frame.deficit (h : Frame P p) :
    deficit P = ∑ i, p i * logb 2 ((Fintype.card I : ℝ)*p i) := by
  rw [h.density.deficit_eq]
  exact h.sums (fun a => a * logb 2 ((Fintype.card I : ℝ)*a))

lemma Frame.bounded (h : Frame P p) {b : ℝ}
    (hb : ∀ i, (Fintype.card I : ℝ) * p i ≤ 2^b) : boundedSpectrum P b := by
  obtain ⟨U,_,hU,he⟩ := h.gram
  have hd : ((↑((2:ℝ)^b) : ℂ) • (1 : Matrix I I ℂ) -
      (Fintype.card I : ℂ) • Loss.D p).PosSemidef := by
    unfold Loss.D
    rw [← diagonal_one, ← diagonal_smul, ← diagonal_smul, diagonal_sub]
    apply PosSemidef.diagonal
    intro i
    simp only [Pi.smul_apply,Pi.zero_apply,smul_eq_mul,mul_one,sub_nonneg]
    exact_mod_cast hb i
  have hx := hd.mul_mul_conjTranspose_same U
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_one,hU,← he] at hx
  exact hx

variable {J : Type} [Fintype J] [DecidableEq J]

lemma Frame.relabel (h : Frame P p) (e : I ≃ J) :
    Frame (reindex e e P) (p ∘ e.symm) := by
  obtain ⟨U,hu,hv,he⟩ := h.gram
  let R := reindexAlgEquiv ℂ ℂ e
  have hr : R (Loss.D p) = Loss.D (p ∘ e.symm) := by
    ext i j
    by_cases hij : i = j <;> simp [R,Loss.D,reindex_apply,hij]
  refine ⟨⟨R U, ?_, ?_, ?_⟩, fun i => h.nn (e.symm i), (e.symm.sum_comp p).trans h.sum⟩
  · rw [show (R U)ᴴ = R Uᴴ from conjTranspose_reindex ..,← map_mul,hu,map_one]
  · rw [show (R U)ᴴ = R Uᴴ from conjTranspose_reindex ..,← map_mul,hv,map_one]
  · change R P = _
    rw [he,map_mul,map_mul,hr,show (R U)ᴴ = R Uᴴ from conjTranspose_reindex ..]

lemma density.relabel (h : density P) (e : I ≃ J) : density (reindex e e P) :=
  (h.frame.relabel e).density

lemma density.deficit_relabel (h : density P) (e : I ≃ J) :
    deficit (reindex e e P) = deficit P := by
  rw [deficit,deficit,(h.frame.relabel e).entropy, h.frame.entropy,
    Fintype.card_congr e]
  exact congrArg (_ - ·) (e.symm.sum_comp (fun i => h.1.isHermitian.eigenvalues i *
    (-logb 2 (h.1.isHermitian.eigenvalues i))))

lemma boundedSpectrum.relabel {b : ℝ} (h : boundedSpectrum P b) (hd : density P)
    (e : I ≃ J) : boundedSpectrum (reindex e e P) b := by
  apply (hd.frame.relabel e).bounded
  intro i
  rw [← Fintype.card_congr e]
  exact h.eigen hd.1 (e.symm i)

end
end QuantumCDS
