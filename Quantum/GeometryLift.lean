import Quantum.GeometryBundle
import Quantum.GeometryPower

/-!
# Lifting the wire amplifier through the three-layer swap

A route in the wire amplifier is augmented by the intermediate equalities.
The ideal labels have unique internal completions. More generally, if
two accepted inputs differ by an ideal word in each layer, their packed
words differ by ideal wire labels. Separation in the wire amplifier then
forces equality of every input leg.
-/

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Tensor.Robust
namespace QuantumCDS.Geometry.Swap
open Filter
open scoped Classical
noncomputable section

variable {m q R : ℕ} {w b ε : ℝ} {W : Wires Plane}

private def chunk {U : Type} (x : U × Fin 3 → Tile m q) (u : U) : Layers m q :=
  fun i => x (u,i)

private lemma supported (x : Tile m q) : ind (x ∈ gate m q) ≠ 0 ↔ x ∈ gate m q := by
  simp [ind]

private def lift (a : Amplifier (wires m q w b).layout (wires m q w b).tensor
    (wires m q w b).Similar (wires m q w b).cost W ε R) :
    Amplifier (tile m q w b) (fun x => ind (x ∈ gate m q))
      (fun x y => x-y ∈ gate m q) (wires m q w b).cost W ε (3*R) where
  U := a.U × Fin 3
  H := a.H
  card := by rw [Fintype.card_prod, Fintype.card_fin, a.card]; ring
  place j := a.place j.1 ∘ spin j.2
  scale j x y := by
    simp only [Function.comp_apply, a.scale, spin_dist, Nat.cast_mul, Nat.cast_ofNat, mul_inv]
    ring
  route := by
    let L := Layout.pi fun j : a.U × Fin 3 => (tile m q w b).map (a.place j.1 ∘ spin j.2)
    let M := Layout.pi fun _ : a.H => W.layout
    let f := fun (x : a.U × Fin 3 → Tile m q) u => pack w b (chunk x u)
    obtain ⟨ok, ho⟩ := a.route
    refine ⟨fun p => (∀ u, join (chunk p.1 u)) ∧ ok (f p.1, p.2), ?_, ?_, ?_⟩
    · have hJ : Pays (L.prod M) (fun p => ∀ u, join (chunk p.1 u)) 0 := by
        apply Pays.all_zero
        intro u
        exact (join_price (a.place u)).pull (L' := L.prod M) (f := fun p => chunk p.1 u)
          (fun _ _ _ hp j => hp.1 (u,j))
      have hF : L.Local (Layout.pi fun u => (wires m q w b).layout.map (a.place u)) f :=
        fun s x y h u => pack_local (a.place u) s (x := chunk x u) (y := chunk y u)
          (fun j => h (u,j))
      have hK := ho.tp.pull (M := L.prod M) (f := fun p => (f p.1,p.2))
        (fun s _ _ hp => ⟨hF s hp.1,hp.2⟩)
      exact ((hJ.tp.mul hK).mono (zero_add _).le).congr fun _ => (ind_and ..).symm
    · intro z
      rw [ho.support]
      constructor
      · rintro ⟨y,hy,hz⟩
        choose x hx hj he using fun u => cover (y u) (hy u)
        let X := fun j : a.U × Fin 3 => x j.1 j.2
        refine ⟨X, fun j => (supported _).mpr (hx j.1 j.2), hj, ?_⟩
        have hxy : f X = y := funext he
        rw [hxy]
        exact hz
      · rintro ⟨x,hx,hj,hz⟩
        exact ⟨f x, fun u => good _ (hj u) (fun j => (supported _).mp (hx (u,j))), hz⟩
    · intro z x y hx hy h
      have hf : f x = f y := ho.sep z hx.2 hy.2 (fun u =>
        similar _ _ (hx.1 u) (hy.1 u) (fun j => h (u,j)))
      funext j
      exact congrFun (unique _ _ (hx.1 j.1) (hy.1 j.1) (fun i => h (j.1,i))
        (congrFun hf j.1)) j.2

lemma expands (m q : ℕ) (w b : ℝ) :
    Expands (tile m q w b) (fun x => ind (x ∈ gate m q)) (gate m q) (wires m q w b).cost := by
  intro ε hε
  obtain ⟨W,hW⟩ := (wires m q w b).amplifies hε
  refine ⟨W, fun N => ?_⟩
  obtain ⟨R,⟨a⟩,hR⟩ := (hW.and (eventually_ge_atTop N)).exists
  exact ⟨3*R, by omega, ⟨lift a⟩⟩

end
end QuantumCDS.Geometry.Swap
