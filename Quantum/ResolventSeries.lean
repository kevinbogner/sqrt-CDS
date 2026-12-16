import Quantum.Relative

/-!
# Products in resolvent letters

The grading is a lower bound on word length. Multiplication adds
grades, so one resolvent letter between two filters of positive grade
produces only words of length at least three.
-/
namespace QuantumCDS.Uniform
noncomputable section
open Matrix Choi Filter Finset MeasureTheory Set Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K A B I J : Type} [Fintype K] [Fintype A] [Fintype B] [Fintype I] [Fintype J]


abbrev MatrixFamily := ∀ x : Input, ℝ → Mat x.K

inductive Series (k : ℕ) : MatrixFamily → Prop
  | atom (w : List Symbol) (h : k ≤ w.length) :
      Series k (fun x u => product x.state u w)
  | add {F G : MatrixFamily} (hf : Series k F) (hg : Series k G) :
      Series k (fun x u => F x u + G x u)
  | smul {F : MatrixFamily} (a : ℝ) (hf : Series k F) :
      Series k (fun x u => a • F x u)

namespace Series
variable {F G : MatrixFamily} {k l : ℕ}

theorem lower (h : Series k F) (hk : l ≤ k) : Series l F := by
  induction h with
  | atom w hw => exact .atom w (hk.trans hw)
  | add _ _ h1 h2 => exact .add h1 h2
  | smul a _ hh => exact .smul a hh

theorem single (a : Symbol) : Series 1 (fun x u => chunk x.state u a) := by
  simpa [product] using atom (k := 1) [a] (by simp)

theorem mul (h : Series k F) (hg : Series l G) :
    Series (k+l) (fun x u => F x u * G x u) := by
  induction h with
  | add _ _ h1 h2 => simpa only [Matrix.add_mul] using h1.add h2
  | smul a _ hh => simpa only [Matrix.smul_mul] using Series.smul a hh
  | atom w hw =>
    induction hg with
    | atom v hv =>
      simpa only [product, List.map_append, List.prod_append] using
        atom (k := k+l) (w ++ v) (by rw [List.length_append]; omega)
    | add _ _ h1 h2 => simpa only [Matrix.mul_add] using h1.add h2
    | smul a _ hh => simpa only [Matrix.mul_smul] using Series.smul a hh

theorem pow (h : Series 1 F) (n : ℕ) : Series n (fun x u => F x u ^ n) := by
  induction n with
  | zero => simpa [product] using atom (k := 0) [] (by simp)
  | succ n ih => simpa only [pow_succ] using ih.mul h

omit [Fintype I] in
theorem sum {F : I → MatrixFamily} (s : Finset I) (h : ∀ i, Series k (F i)) :
    Series k (fun x u => ∑ i ∈ s, F i x u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Series.smul 0 (atom (k := k) (List.replicate k none) (by simp))
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

theorem cont (h : Series k F) (x : Input) : ContinuousOn (F x) (Set.Ioi 0) := by
  induction h with
  | atom w _ => exact product_cont x.nonneg w
  | add _ _ h1 h2 => exact h1.add h2
  | smul a _ hh => exact (continuousOn_const (c := a)).smul hh

theorem approx (h : Series 3 F) (hm : MomentApproximation) :
    Approx (fun x => avg (fun u => (F x u).trace.re)) := by
  induction h with
  | atom w hw => exact hm w hw
  | add hf hg h1 h2 =>
    refine approx_of_eventuallyEq ?_ (h1.add h2)
    intro x
    filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
    simp only [trace_add, Complex.add_re]
    exact avg_add hT (trace_good (hf.cont x)) (trace_good (hg.cont x))
  | smul a _ hh =>
    refine approx_of_eventuallyEq ?_ (hh.mul a)
    intro x
    filter_upwards with T
    simp only [trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
    exact avg_mul _ _ _
end Series

end
end QuantumCDS.Uniform
