import Quantum.CyclePair
import Quantum.CycleWrap
import Quantum.EntropyScale

/-!
# Every integrated ordered word of length at least three

Each phase of a cycle gives a valid pair of local maps. We extract
a coefficient from the corresponding entropy difference, then sum
these coefficients with fixed frequencies to isolate one ordered word.
-/
namespace QuantumCDS.Uniform
noncomputable section
open Matrix Choi Filter Finset MeasureTheory Set Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K A B I J : Type} [Fintype K] [Fintype A] [Fintype B] [Fintype I] [Fintype J]


variable {n : ℕ} [NeZero n]

theorem cycle_coefficient (hn : 3 ≤ n) (w : Fin n → Symbol) (z : ℂ) (hz : ‖z‖ = 1) :
    Approx (fun x => avg (trMoment (base n x.state) (direction w z x.state) n)) := by
  let P := fun x : Input => base n x.state
  let M := fun x : Input => direction w z x.state
  have hp (x : Input) : 0 ≤ P x := cycle_base _ _ x.nonneg
  have hm (x : Input) : Relative (P x) (M x) := cycle_relative w z hz _ x.nonneg
  have ht (x : Input) : (M x).trace = 0 := cycle_trace hn w z _
  have hb (x : Input) : (P x).trace.re < (n:ℝ)+1 := by
    have hu : (P x).trace = ∑ _ : Fin n, (marginal x.state).trace := by
      simp only [P, base, Matrix.trace, diag_apply, Fintype.sum_prod_type, ite_true]
    rw [hu]
    simp [trace_marginal, x.unit]
  have hpair (t : ℝ) (ht' : 0 < t) (ht'' : t ≤ 1/2) :
      Approx (fun x _ => deficit (P x - t • M x) - deficit (P x)) := by
    convert (cycle_pair hn w z hz t ht' ht'').mul (n:ℝ) using 1
    funext x _
    have hs : 0 ≤ P x - t • M x := (hm x).shrink (hp x) ht'.le (by linarith)
    have he : (P x - t • M x).trace = (P x).trace := by
      rw [trace_sub,trace_smul,ht x,smul_zero,sub_zero]
    have hn' : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
    change _ = (n:ℝ) * (deficit ((n:ℝ)⁻¹ • (P x - t • M x)) -
        deficit ((n:ℝ)⁻¹ • (P x - (0:ℝ) • M x)))
    rw [zero_smul,sub_zero,deficit_scaled hs (hp x) he (inv_pos.mpr hn'),
      mul_inv_cancel_left₀ hn'.ne']
  have hh := power_approx (J := fun x => Fin n × x.K) (P := P) (M := M)
    (by positivity : 0 < (n:ℝ)+1) hp hb hm ht hpair (n-1)
  rw [Nat.sub_add_cancel (NeZero.pos n)] at hh
  exact hh

theorem cycle_moment (hn : 3 ≤ n) (w : Fin n → Symbol) :
    Approx (moment (List.ofFn w)) := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (2*n:ℕ))
  have hζ : IsPrimitiveRoot ζ (2*n) := Complex.isPrimitiveRoot_exp _ (by omega)
  let c := (1/2:ℝ)^n * (4*n) * n
  have hc : 0 < c := by unfold c; positivity
  let F (j : ℕ) (x : Input) := trMoment (base n x.state) (direction w (ζ^j) x.state) n
  let a (j : ℕ) := ((ζ^j)^n).re
  have h (j : ℕ) : Approx (fun x T => a j * avg (F j x) T) :=
    (cycle_coefficient hn w _ (phase_norm hζ (by omega) j)).mul _
  refine approx_of_eventuallyEq ?_ ((approx_sum (F := fun j x T => a j * avg (F j x) T)
    (range (2*n)) h).mul c⁻¹)
  intro x
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  have hf (j : ℕ) : Good (fun u => a j * F j x u) :=
    continuousOn_const.mul (trMoment_good (cycle_base n _ x.nonneg) _ n)
  have he := avg_eq hT (fun _ hu => phase_extract w x.nonneg hζ hu)
  change avg (fun u => ∑ j ∈ range (2*n), a j * F j x u) T =
    avg (fun u => c * (product x.state u (List.ofFn w)).trace.re) T at he
  rw [avg_sum _ hT hf, avg_mul] at he
  simp only [avg_mul] at he
  rw [he, inv_mul_cancel_left₀ hc.ne']
  rfl

theorem moments : MomentApproximation := by
  intro w hw
  have : NeZero w.length := ⟨by omega⟩
  simpa only [List.ofFn_get] using cycle_moment hw w.get

end
end QuantumCDS.Uniform
