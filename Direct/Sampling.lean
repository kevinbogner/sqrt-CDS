import Direct.LawMeans

/-! First sample the outer law on the two tests (sum and absolute difference)
of exact inner means. For each selected outer point sample a separate inner
list, approximating both secret bits simultaneously on all input pairs. -/
namespace ExplicitCDS.Direct
noncomputable section
open Real Finset
open scoped BigOperators

private theorem abs_expect_sub {m : ℕ} [NeZero m] {f g : Fin m → ℝ} {a : ℝ}
    (h : ∀ i, |f i - g i| ≤ a) : |(𝔼 i, f i) - 𝔼 i, g i| ≤ a := by
  rw [← expect_sub_distrib, abs_le]
  exact ⟨(Fintype.expect_const (ι := Fin m) (-a)).symm.le.trans
    (expect_le_expect fun i _ => (abs_le.mp (h i)).1),
    (expect_le_expect (g := fun _ => a) fun i _ => (abs_le.mp (h i)).2).trans_eq
      (Fintype.expect_const _)⟩

theorem sampling : Sampling := by
  intro η hη
  let δ := min (η/3) (1/2)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1/2 := min_le_right _ _
  have hd'' : δ ≤ η/3 := min_le_left _ _
  obtain ⟨C,hC,hsize⟩ := law_means hd hd'
  refine ⟨C,hC,?_⟩
  intro n t ht Ω T _ _ μ ρ W hW
  obtain ⟨m,hm,hs,hlog⟩ := hsize n t ht
  let A (s : Bool) (x y : Word n) (i : Ω) := ρ.avg fun j => W s i j x y
  have hA (s : Bool) (x y : Word n) (i : Ω) : A s x y i ∈ Set.Icc (0:ℝ) (2^t) :=
    ⟨(ρ.avg_const 0).symm.le.trans (ρ.avg_mono fun j => (hW.2.1 s i j x y).1),
      (ρ.avg_mono (g := fun _ => 2^t) fun j => (hW.2.1 s i j x y).2).trans_eq (ρ.avg_const _)⟩
  let F (z : Tests n) (i : Ω) :=
    if z.2 then |A false z.1.1 z.1.2 i - A true z.1.1 z.1.2 i|
    else A false z.1.1 z.1.2 i + A true z.1.1 z.1.2 i
  have hF (z : Tests n) (i : Ω) : F z i ∈ Set.Icc (0:ℝ) (2*2^t) := by
    obtain ⟨h0,h1⟩ := hA false z.1.1 z.1.2 i
    obtain ⟨h2,h3⟩ := hA true z.1.1 z.1.2 i
    unfold F
    split
    · exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · exact ⟨add_nonneg h0 h2, by linarith⟩
  obtain ⟨p,hp⟩ := hs Ω μ F hF
  have hin (i : Fin m) : ∃ q : Fin m → T, ∀ (s : Bool) (x y : Word n),
      |(𝔼 j, W s (p i) (q j) x y) - A s x y (p i)| ≤ δ := by
    let G (z : Tests n) (u : T) := W z.2 (p i) u z.1.1 z.1.2
    have hG (z : Tests n) (u : T) : G z u ∈ Set.Icc (0:ℝ) (2*2^t) :=
      ⟨(hW.2.1 _ _ _ _ _).1, (hW.2.1 _ _ _ _ _).2.trans (by linarith [show 0 < (2:ℝ)^t by positivity])⟩
    obtain ⟨q,hq⟩ := hs T ρ G hG
    exact ⟨q,fun s x y => hq ((x,y),s)⟩
  choose q hq using hin
  let P : Weights n (Fin m) (Fin m) := fun s i j => W s (p i) (q i j)
  have hcell (s : Bool) (i : Fin m) (x y : Word n) :
      |cell P s i x y - A s x y (p i)| ≤ δ := hq i s x y
  refine ⟨m,m,hm,hm,P,⟨fun s i j => hW.1 s (p i) (q i j),
    fun s i j x y => (hW.2.1 s (p i) (q i j) x y).1, ?_⟩,hlog,?_⟩
  · intro x y
    have hi : |(𝔼 i, (cell P false i x y + cell P true i x y)) -
        𝔼 i, F ((x,y),false) (p i)| ≤ 2*δ := by
      apply abs_expect_sub
      intro i
      change |cell P false i x y + cell P true i x y -
        (A false x y (p i) + A true x y (p i))| ≤ 2*δ
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp (hcell false i x y)).1, (abs_le.mp (hcell false i x y)).2,
        (abs_le.mp (hcell true i x y)).1, (abs_le.mp (hcell true i x y)).2]
    have hμ : μ.avg (F ((x,y),false)) ≤ 2 := by
      change (μ.avg fun i => A false x y i + A true x y i) ≤ 2
      rw [μ.avg_add]
      exact (add_le_add (hW.2.2 false x y) (hW.2.2 true x y)).trans (by norm_num)
    linarith [(abs_le.mp hi).2, (abs_le.mp (hp ((x,y),false))).2]
  · intro x y
    have hi : |empirical P x y - 𝔼 i, F ((x,y),true) (p i)| ≤ 2*δ := by
      unfold empirical
      apply abs_expect_sub
      intro i
      change |(|cell P false i x y - cell P true i x y|) -
        (|A false x y (p i) - A true x y (p i)|)| ≤ 2*δ
      apply (abs_abs_sub_abs_le_abs_sub _ _).trans
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp (hcell false i x y)).1, (abs_le.mp (hcell false i x y)).2,
        (abs_le.mp (hcell true i x y)).1, (abs_le.mp (hcell true i x y)).2]
    have ho : |(𝔼 i, F ((x,y),true) (p i)) - signal μ ρ W x y| ≤ δ := hp ((x,y),true)
    exact (abs_sub_le _ _ _).trans ((add_le_add hi ho).trans (by linarith))

end
end ExplicitCDS.Direct
