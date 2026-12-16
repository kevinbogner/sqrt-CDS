import Direct.Defs
import Quantum.Budget

/-! # Absorbing the logarithmic overhead of the empirical lists -/
namespace ExplicitCDS.Direct
open Real

theorem signal_bound (hs : Sampling) (hl : HardList) : HardSignal := by
  intro h hh
  obtain ⟨C,hC,H⟩ := hs (h/2) (by positivity)
  obtain ⟨d,hd,m,h₀⟩ := hl (h/2) (by positivity)
  obtain ⟨m',h₁⟩ := QuantumCDS.overhead_small (show 0 < d/(2*(C+1)) by positivity)
  refine ⟨d/(2*C),by positivity,max m m',?_⟩
  intro n hn t ht Ω T _ _ μ ρ W hW hsig
  obtain ⟨j,l,_,_,P,hP,hlog,herr⟩ := H n t ht Ω T μ ρ W hW
  have he := (abs_sub_abs_le_abs_sub (QuantumCDS.bias (signal μ ρ W))
      (QuantumCDS.bias (empirical P))).trans
    (QuantumCDS.bias_lipschitz (fun x y => (abs_sub_comm _ _).trans_le (herr x y)))
  have hp := h₀ n (le_of_max_le_left hn) j l P hP (by linarith)
  have hc := (le_div_iff₀ (show 0 < 2*(C+1) by positivity)).mp
    (by rw [← div_mul_eq_mul_div]; exact h₁ n (le_of_max_le_right hn) :
      1 + logb 2 ((n:ℝ)+2) ≤ d * sqrt n / (2*(C+1)))
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

end ExplicitCDS.Direct
