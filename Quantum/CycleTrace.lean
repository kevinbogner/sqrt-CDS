import Quantum.CycleDefs

/-!
# Trace of a full turn around the cycle

The diagonal blocks have equal traces by cyclicity. Starting at zero,
the block of the nth power is the ordered product along the list.
-/
namespace QuantumCDS.Uniform
noncomputable section
open Matrix Choi Filter Finset MeasureTheory Set Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K A B I J : Type} [Fintype K] [Fintype A] [Fintype B] [Fintype I] [Fintype J]


open scoped Fin.CommRing
variable {n : ℕ} [NeZero n] [DecidableEq K]

def hop (F : Fin n → Mat K) : Mat (Fin n × K) :=
  fun i j => if i.1 + 1 = j.1 then F i.1 i.2 j.2 else 0

def slot (X : Mat (Fin n × K)) (i j : Fin n) : Mat K := X.submatrix (i,·) (j,·)

omit [DecidableEq K] in
theorem hop_left (F : Fin n → Mat K) (X : Mat (Fin n × K)) (i j : Fin n) :
    slot (hop F * X) i j = F i * slot X (i+1) j := by
  ext a b
  simp [slot, submatrix_apply, Matrix.mul_apply, hop, Fintype.sum_prod_type, ite_mul]

omit [DecidableEq K] in
theorem hop_right (F : Fin n → Mat K) (X : Mat (Fin n × K)) (i j : Fin n) :
    slot (X * hop F) i (j+1) = slot X i j * F j := by
  ext a b
  simp [slot, submatrix_apply, Matrix.mul_apply, hop, Fintype.sum_prod_type, mul_ite]

theorem hop_cycle (F : Fin n → Mat K) (i : Fin n) :
    (slot ((hop F)^n) i i).trace = (slot ((hop F)^n) (i+1) (i+1)).trace := by
  have hn := NeZero.pos n
  let X := (hop F)^(n-1)
  have he : (hop F)^n = hop F * X := by
    unfold X
    rw [← pow_succ', Nat.sub_add_cancel hn]
  have he' : (hop F)^n = X * hop F := by
    unfold X
    rw [← pow_succ, Nat.sub_add_cancel hn]
  conv_lhs => rw [he,hop_left]
  conv_rhs => rw [he',hop_right]
  exact trace_mul_comm _ _

theorem hop_from_zero (F : Fin n → Mat K) (m : ℕ) :
    slot ((hop F)^m) 0 (Nat.cast m : Fin n) = ((List.range m).map fun i : ℕ => F (Nat.cast i : Fin n)).prod := by
  induction m with
  | zero =>
    ext a b
    simp [slot, Matrix.one_apply]
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ, hop_right, ih, List.range_succ, List.map_append,
      List.prod_append, List.map_singleton, List.prod_singleton]

theorem hop_trace (F : Fin n → Mat K) :
    ((hop F)^n).trace = (n:ℂ) * (List.ofFn F).prod.trace := by
  have he (m : ℕ) : (slot ((hop F)^n) (Nat.cast m : Fin n) (Nat.cast m : Fin n)).trace =
      (slot ((hop F)^n) 0 0).trace := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ, ← hop_cycle, ih]
  have he' (i : Fin n) : (slot ((hop F)^n) i i).trace =
      (slot ((hop F)^n) 0 0).trace := by simpa using he i.val
  have hl : ((List.range n).map fun i : ℕ => F (Nat.cast i : Fin n)) = List.ofFn F := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      congr 1
      ext
      simp at hj
      simp [Fin.val_natCast, Nat.mod_eq_of_lt hj]
  have hx := hop_from_zero F n
  rw [hl,Fin.natCast_self] at hx
  calc
    _ = ∑ i, (slot ((hop F)^n) i i).trace := by
      rw [Matrix.trace,Fintype.sum_prod_type]
      rfl
    _ = _ := by
      simp only [he',hx,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

end
end QuantumCDS.Uniform
