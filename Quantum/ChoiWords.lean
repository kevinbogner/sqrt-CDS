import Quantum.ChoiExpr

/-!
# Expanding expressions into trace words

Each block of a matrix expression is a finite linear combination of
possibly empty words. The score starts with a block of the input, so
the words in the final trace polynomial are all nonempty.
-/
namespace QuantumCDS.Choi
noncomputable section
open Matrix Finset

variable {K : Type} [Fintype K] [DecidableEq K]

structure Terms where
  I : Type
  [finite : Fintype I]
  a : I → ℝ
  w : I → List Letter

attribute [instance] Terms.finite

namespace Terms

def run (p : Terms) (Z : Op K) : Matrix K K ℂ := ∑ i, p.a i • word Z (p.w i)

def single (a : ℝ) (w : List Letter) : Terms := ⟨Unit, fun _ => a, fun _ => w⟩

def add (p q : Terms) : Terms :=
  ⟨p.I ⊕ q.I, Sum.elim p.a q.a, Sum.elim p.w q.w⟩

def scale (a : ℝ) (p : Terms) : Terms := ⟨p.I, fun i => a*p.a i, p.w⟩

def mul (p q : Terms) : Terms :=
  ⟨p.I × q.I, fun i => p.a i.1 * q.a i.2, fun i => p.w i.1 ++ q.w i.2⟩

theorem single_run (a : ℝ) (w : List Letter) (Z : Op K) :
    (single a w).run Z = a • word Z w := by
  change (∑ _ : Unit, a • word Z w) = _
  rw [Fintype.sum_unique]

theorem add_run (p q : Terms) (Z : Op K) : (p.add q).run Z = p.run Z + q.run Z := by
  change (∑ i : p.I ⊕ q.I, Sum.elim p.a q.a i • word Z (Sum.elim p.w q.w i)) = _
  rw [Fintype.sum_sum_type]
  rfl

theorem scale_run (a : ℝ) (p : Terms) (Z : Op K) : (p.scale a).run Z = a • p.run Z := by
  change (∑ i : p.I, (a*p.a i) • word Z (p.w i)) = _
  rw [run, smul_sum]
  exact sum_congr rfl fun i _ => mul_smul _ _ _

theorem mul_run (p q : Terms) (Z : Op K) : (p.mul q).run Z = p.run Z * q.run Z := by
  change (∑ i : p.I × q.I, (p.a i.1 * q.a i.2) • word Z (p.w i.1 ++ q.w i.2)) = _
  rw [Fintype.sum_prod_type,run,run,Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, mul_smul]
  simp only [word,List.map_append,List.prod_append]

end Terms

def Expr.expand : Expr → Q → Q → Terms
  | .input, s, t => Terms.single 1 [(s,t)]
  | .unit, s, t => Terms.single (if s = t then 1 else 0) []
  | .gate u v, s, t => Terms.single (if s = u ∧ t = v then 1 else 0) []
  | .scale a p, s, t => (p.expand s t).scale a
  | .add p q, s, t => (p.expand s t).add (q.expand s t)
  | .mul p q, s, t =>
    ((p.expand s 0).mul (q.expand 0 t)).add ((p.expand s 1).mul (q.expand 1 t))

omit [DecidableEq K] in
theorem block_mul (X Y : Op K) (s t : Q) : block (X*Y) s t =
    block X s 0 * block Y 0 t + block X s 1 * block Y 1 t := by
  ext i j
  simp only [block, submatrix_apply, Matrix.add_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]

theorem Expr.expand_run (p : Expr) (Z : Op K) (s t : Q) :
    (p.expand s t).run Z = block (run Z p) s t := by
  induction p generalizing s t with
  | input => simp [expand,run,Terms.single_run,word]
  | unit =>
    ext i j
    simp only [expand,run,Terms.single_run,word,List.map_nil,List.prod_nil,
      block,submatrix_apply,Matrix.smul_apply,Matrix.one_apply,Prod.mk.injEq]
    split_ifs <;> simp_all
  | gate u v =>
    simp only [expand,run,Terms.single_run,word,List.map_nil,List.prod_nil,gate_block]
    split <;> simp
  | scale a p hp => rw [expand,run,Terms.scale_run,hp]; rfl
  | add p q hp hq => rw [expand,run,Terms.add_run,hp,hq]; rfl
  | mul p q hp hq => simp only [expand,run,Terms.add_run,Terms.mul_run,hp,hq,block_mul]

omit [DecidableEq K] in
theorem trace_blocks (X Y : Op K) :
    (X*Y).trace = ∑ p : Letter, (block X p.1 p.2 * block Y p.2 p.1).trace := by
  rw [← trace_marginal, marginal,Fintype.sum_prod_type,Fin.sum_univ_two]
  simp only [block_mul, trace_add,Fin.sum_univ_two]

def Expr.terms (p : Expr) (i : Letter) := p.expand i.2 i.1

def Expr.scorePoly (p : Expr) : TracePolynomial :=
  let I := Σ i : Letter, (p.terms i).I
  let e := (Fintype.equivFin I).symm
  { m := Fintype.card I
    coeff := fun j => (p.terms (e j).1).a (e j).2 / 2
    words := fun j => (e j).1 :: (p.terms (e j).1).w (e j).2
    ne_nil := fun _ => List.cons_ne_nil _ _ }

theorem Expr.scorePoly_apply (p : Expr) (Z : Op K) : p.scorePoly.apply Z = eval Z (run Z p) := by
  let I := Σ i : Letter, (p.terms i).I
  let e := (Fintype.equivFin I).symm
  let f (z : I) := (p.terms z.1).a z.2 / 2 * (word Z (z.1 :: (p.terms z.1).w z.2)).trace.re
  change (∑ j, f (e j)) = _
  rw [e.sum_comp f,Fintype.sum_sigma,eval,trace_blocks,Complex.re_sum,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [← expand_run,Terms.run,Matrix.mul_sum,trace_sum,Complex.re_sum,Finset.sum_div]
  refine sum_congr rfl fun j _ => ?_
  simp only [f,terms,word,List.map_cons,List.prod_cons,Matrix.mul_smul,trace_smul,
    Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

end
end QuantumCDS.Choi
