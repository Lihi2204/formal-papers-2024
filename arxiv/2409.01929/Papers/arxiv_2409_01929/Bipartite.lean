module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ján Mináč, Tung T. Nguyen, Nguyễn Duy Tân,
   "On the gcd-graphs over polynomial rings", arXiv:2409.01929,
   https://arxiv.org/abs/2409.01929, DOI: https://doi.org/10.4153/s0008414x25101673. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2409_01929.Connectedness
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Bipartiteness of gcd-Graphs over Polynomial Rings

This module formalizes the characterization of bipartite polynomial gcd-graphs `gcdGraph f D` over
`K[X] / (f)`: the even/odd bipartition subgroup structure for connected bipartite gcd-graphs,
non-bipartiteness when `|K| ≠ 2` or `gcd(X * (X + 1), f) = 1`, the partial-divisibility case
(including counterexample without connectedness and sharp repair), the full-divisibility criterion
`|D̄| = 2` when `|K| = 2` and `X * (X + 1) ∣ f`, and the integer gcd-graph analogue on `icgGraph`.
-/

public section

namespace Papers.arxiv_2409_01929

open Polynomial

section BipartiteHelpers

private lemma isBipartite_of_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G →g H) (hH : H.IsBipartite) : G.IsBipartite := by
  obtain ⟨A, B, hAB⟩ := hH.exists_isBipartiteWith
  refine SimpleGraph.IsBipartiteWith.isBipartite (s := φ ⁻¹' A) (t := φ ⁻¹' B) ?_
  refine ⟨hAB.disjoint.preimage φ, fun u v huv => ?_⟩
  exact hAB.mem_of_adj (φ.map_rel huv)

private lemma not_isBipartite_of_triangle {V : Type*} {G : SimpleGraph V} {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u) : ¬ G.IsBipartite := by
  intro hbip
  obtain ⟨A, B, hAB⟩ := hbip.exists_isBipartiteWith
  rcases hAB.mem_of_adj huv with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
  · have hwA : w ∈ A := hAB.mem_of_mem_adj' hvB hvw.symm
    have huB : u ∈ B := hAB.mem_of_mem_adj hwA hwu
    exact Set.disjoint_left.mp hAB.disjoint huA huB
  · have hwB : w ∈ B := hAB.mem_of_mem_adj hvA hvw
    have huA : u ∈ A := hAB.mem_of_mem_adj' hwB hwu.symm
    exact Set.disjoint_left.mp hAB.disjoint huA huB

private lemma walk_parity_mem_of_isBipartiteWith {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hAB : G.IsBipartiteWith A B) {u v : V} (w : G.Walk u v) :
    (u ∈ A → (Even w.length → v ∈ A) ∧ (Odd w.length → v ∈ B)) ∧
      (u ∈ B → (Even w.length → v ∈ B) ∧ (Odd w.length → v ∈ A)) := by
  induction w with
  | nil =>
    refine ⟨fun huA => ⟨fun _ => huA, fun hodd => absurd hodd (by simp)⟩,
      fun huB => ⟨fun _ => huB, fun hodd => absurd hodd (by simp)⟩⟩
  | @cons a b c hab w' ih =>
    refine ⟨fun haA => ?_, fun haB => ?_⟩
    · have hbB : b ∈ B := hAB.mem_of_mem_adj haA hab
      refine ⟨fun hev => (ih.2 hbB).2 ?_, fun hodd => (ih.2 hbB).1 ?_⟩
      · rw [SimpleGraph.Walk.length_cons, Nat.even_add_one] at hev
        exact Nat.not_even_iff_odd.mp hev
      · rw [SimpleGraph.Walk.length_cons, Nat.odd_add_one] at hodd
        exact Nat.not_odd_iff_even.mp hodd
    · have hbA : b ∈ A := hAB.mem_of_mem_adj' haB hab.symm
      refine ⟨fun hev => (ih.1 hbA).2 ?_, fun hodd => (ih.1 hbA).1 ?_⟩
      · rw [SimpleGraph.Walk.length_cons, Nat.even_add_one] at hev
        exact Nat.not_even_iff_odd.mp hev
      · rw [SimpleGraph.Walk.length_cons, Nat.odd_add_one] at hodd
        exact Nat.not_odd_iff_even.mp hodd

/-- General bipartition structure for a connected bipartite symmetric circulant graph on a
nontrivial additive abelian group. -/
private lemma circulantGraph_bipartite_structure {G : Type*} [AddCommGroup G] [Nontrivial G]
    {S : Set G} (hS : ∀ x ∈ S, -x ∈ S) (h0 : (0 : G) ∉ S)
    (hconn : (SimpleGraph.circulantGraph S).Connected)
    (hbip : (SimpleGraph.circulantGraph S).IsBipartite) :
    let I : AddSubgroup G := AddSubgroup.closure {z : G | ∃ x ∈ S, ∃ y ∈ S, z = x + y}
    let I₁ : Set G := {x : G | ∃ h ∈ S, x - h ∈ I}
    I.index = 2 ∧
      (SimpleGraph.circulantGraph S).IsBipartiteWith (I : Set G) I₁ ∧
      (I : Set G) ∪ I₁ = Set.univ ∧
      Disjoint (I : Set G) I₁ ∧
      (∀ x : G, 2 • x ∈ I) := by
  classical
  dsimp only
  set I : AddSubgroup G := AddSubgroup.closure {z : G | ∃ x ∈ S, ∃ y ∈ S, z = x + y}
  set I₁ : Set G := {x : G | ∃ h ∈ S, x - h ∈ I}
  obtain ⟨A, B, hAB⟩ := hbip.exists_isBipartiteWith
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : G)
  obtain ⟨w₀⟩ := hconn.preconnected 0 u₀
  have h0adj : ∃ h₀ : G, h₀ ∈ S ∧ (SimpleGraph.circulantGraph S).Adj 0 h₀ := by
    cases w₀ with
    | nil => exact absurd rfl hu₀.symm
    | @cons _ b _ hab _ =>
      have hbS : b ∈ S := by
        change (0 : G) ≠ b ∧ ((0 : G) - b ∈ S ∨ b - 0 ∈ S) at hab
        rcases hab.2 with h1 | h2
        · simpa using hS _ h1
        · simpa using h2
      exact ⟨b, hbS, hab⟩
  obtain ⟨h₀, hh₀S, hh₀adj⟩ := h0adj
  have hAB0 : ∃ A' B' : Set G, (SimpleGraph.circulantGraph S).IsBipartiteWith A' B' ∧ 0 ∈ A' := by
    rcases hAB.mem_of_adj hh₀adj with ⟨h0A, _⟩ | ⟨h0B, _⟩
    · exact ⟨A, B, hAB, h0A⟩
    · exact ⟨B, A, hAB.symm, h0B⟩
  clear hAB A B
  obtain ⟨A, B, hAB, h0A⟩ := hAB0
  have heven_walk : ∀ z ∈ I, ∀ u : G,
      ∃ w : (SimpleGraph.circulantGraph S).Walk u (u + z), Even w.length := by
    intro z hz
    induction hz using AddSubgroup.closure_induction with
    | mem z hz =>
      rcases hz with ⟨x, hx, y, hy, rfl⟩
      intro u
      have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
      have hy0 : y ≠ 0 := fun h => h0 (h ▸ hy)
      have hadj1 : (SimpleGraph.circulantGraph S).Adj u (u + x) := by
        change u ≠ u + x ∧ (u - (u + x) ∈ S ∨ (u + x) - u ∈ S)
        exact ⟨fun h => hx0 (by simpa using h.symm), Or.inr (by simpa using hx)⟩
      have hadj2 : (SimpleGraph.circulantGraph S).Adj (u + x) (u + (x + y)) := by
        change u + x ≠ u + (x + y) ∧ ((u + x) - (u + (x + y)) ∈ S ∨ (u + (x + y)) - (u + x) ∈ S)
        refine ⟨fun h => hy0 ?_, Or.inr ?_⟩
        · have := congrArg (fun t => t - (u + x)) h
          simpa [add_assoc] using this.symm
        · have : u + (x + y) - (u + x) = y := by abel
          rw [this]; exact hy
      exact ⟨SimpleGraph.Walk.cons hadj1 (SimpleGraph.Walk.cons hadj2 SimpleGraph.Walk.nil),
        by simp⟩
    | zero => intro u; exact ⟨SimpleGraph.Walk.nil.copy rfl (add_zero u).symm, by simp⟩
    | add x y _ _ ihx ihy =>
      intro u
      obtain ⟨w₁, hw₁⟩ := ihx u
      obtain ⟨w₂, hw₂⟩ := ihy (u + x)
      refine ⟨(w₁.append w₂).copy rfl (by abel), ?_⟩
      simp [SimpleGraph.Walk.length_append, hw₁, hw₂, Even.add]
    | neg x _ ihx =>
      intro u
      obtain ⟨w, hw⟩ := ihx (u - x)
      refine ⟨w.reverse.copy (by abel) (by abel), ?_⟩
      simpa using hw
  have hI_sub_A : (I : Set G) ⊆ A := by
    intro z hz
    obtain ⟨w, hw⟩ := heven_walk z hz 0
    let w0 : (SimpleGraph.circulantGraph S).Walk 0 z := w.copy rfl (zero_add z)
    have hw0 : Even w0.length := by simpa [w0] using hw
    exact ((walk_parity_mem_of_isBipartiteWith hAB w0).1 h0A).1 hw0
  have hI₁_sub_B : I₁ ⊆ B := by
    rintro x ⟨h, hhS, hxh⟩
    obtain ⟨w, hw⟩ := heven_walk (x - h) hxh 0
    let w0 : (SimpleGraph.circulantGraph S).Walk 0 (x - h) := w.copy rfl (zero_add (x - h))
    have hw0 : Even w0.length := by simpa [w0] using hw
    have hh0 : h ≠ 0 := fun heq => h0 (heq ▸ hhS)
    have hadj : (SimpleGraph.circulantGraph S).Adj (x - h) x := by
      change x - h ≠ x ∧ ((x - h) - x ∈ S ∨ x - (x - h) ∈ S)
      exact ⟨fun heq => hh0 (by simpa using congrArg (fun t => x - t) heq),
        Or.inr (by simpa using hhS)⟩
    let w' : (SimpleGraph.circulantGraph S).Walk 0 x :=
      w0.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
    have hodd : Odd w'.length := by
      simp only [w', SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_nil]
      exact hw0.add_one
    exact ((walk_parity_mem_of_isBipartiteWith hAB w').1 h0A).2 hodd
  have hI₁_add_I₁ : ∀ x ∈ I₁, ∀ y ∈ I₁, x + y ∈ I := by
    rintro x ⟨h₁, hh₁, hx⟩ y ⟨h₂, hh₂, hy⟩
    have hsum : x + y = (x - h₁) + (y - h₂) + (h₁ + h₂) := by abel
    rw [hsum]
    exact AddSubgroup.add_mem _ (AddSubgroup.add_mem _ hx hy)
      (AddSubgroup.subset_closure ⟨h₁, hh₁, h₂, hh₂, rfl⟩)
  let U : AddSubgroup G :=
    { carrier := (I : Set G) ∪ I₁
      zero_mem' := Or.inl (AddSubgroup.zero_mem I)
      add_mem' := by
        rintro x y (hx | ⟨h₁, hh₁, hx⟩) (hy | ⟨h₂, hh₂, hy⟩)
        · exact Or.inl (AddSubgroup.add_mem I hx hy)
        · exact Or.inr ⟨h₂, hh₂, by
            rw [show x + y - h₂ = x + (y - h₂) by abel]
            exact AddSubgroup.add_mem I hx hy⟩
        · exact Or.inr ⟨h₁, hh₁, by
            rw [show x + y - h₁ = (x - h₁) + y by abel]
            exact AddSubgroup.add_mem I hx hy⟩
        · exact Or.inl (hI₁_add_I₁ x ⟨h₁, hh₁, hx⟩ y ⟨h₂, hh₂, hy⟩)
      neg_mem' := by
        rintro x (hx | ⟨h, hh, hx⟩)
        · exact Or.inl (AddSubgroup.neg_mem I hx)
        · exact Or.inr ⟨-h, hS h hh, by
            rw [show -x - -h = -(x - h) by abel]
            exact AddSubgroup.neg_mem I hx⟩ }
  have hU_top : (I : Set G) ∪ I₁ = Set.univ := by
    have hle : AddSubgroup.closure S ≤ U := by
      rw [AddSubgroup.closure_le]
      intro s hs
      exact Or.inr ⟨s, hs, by rw [sub_self]; exact AddSubgroup.zero_mem I⟩
    rw [(circulantGraph_connected_iff hS).mp hconn] at hle
    ext x
    simp only [Set.mem_univ, iff_true]
    exact hle (AddSubgroup.mem_top x)
  have hdisj : Disjoint (I : Set G) I₁ := hAB.disjoint.mono hI_sub_A hI₁_sub_B
  have hIA : (I : Set G) = A := by
    refine Set.Subset.antisymm hI_sub_A fun x hxA => ?_
    have hxU : x ∈ (I : Set G) ∪ I₁ := hU_top.symm ▸ Set.mem_univ x
    rcases hxU with hxI | hxI₁
    · exact hxI
    · exact absurd (hI₁_sub_B hxI₁) (Set.disjoint_left.mp hAB.disjoint hxA)
  have hI₁B : I₁ = B := by
    refine Set.Subset.antisymm hI₁_sub_B fun x hxB => ?_
    have hxU : x ∈ (I : Set G) ∪ I₁ := hU_top.symm ▸ Set.mem_univ x
    rcases hxU with hxI | hxI₁
    · exact absurd (hI_sub_A hxI) (Set.disjoint_right.mp hAB.disjoint hxB)
    · exact hxI₁
  have hbipI : (SimpleGraph.circulantGraph S).IsBipartiteWith (I : Set G) I₁ := by
    rwa [hIA, hI₁B]
  have htwo : ∀ x : G, 2 • x ∈ I := by
    intro x
    rw [two_nsmul]
    have hxU : x ∈ (I : Set G) ∪ I₁ := hU_top.symm ▸ Set.mem_univ x
    rcases hxU with hxI | hxI₁
    · exact AddSubgroup.add_mem I hxI hxI
    · exact hI₁_add_I₁ x hxI₁ x hxI₁
  have hidx : I.index = 2 := by
    let c₁ : G ⧸ I := QuotientAddGroup.mk h₀
    have hc₁ne0 : c₁ ≠ 0 := by
      intro h0eq
      have hh₀I : h₀ ∈ I := (QuotientAddGroup.eq_zero_iff h₀).mp h0eq
      have hh₀I₁ : h₀ ∈ I₁ := ⟨h₀, hh₀S, by rw [sub_self]; exact AddSubgroup.zero_mem I⟩
      exact Set.disjoint_left.mp hdisj hh₀I hh₀I₁
    have hqcases : ∀ q : G ⧸ I, q = 0 ∨ q = c₁ := by
      intro q
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      have hxU : x ∈ (I : Set G) ∪ I₁ := hU_top.symm ▸ Set.mem_univ x
      rcases hxU with hxI | ⟨h, hhS, hxh⟩
      · left; exact (QuotientAddGroup.eq_zero_iff x).mpr hxI
      · right
        rw [QuotientAddGroup.eq]
        have hdiff : -x + h₀ = -(x - h) + (-h + h₀) := by abel
        rw [hdiff]
        exact AddSubgroup.add_mem I (AddSubgroup.neg_mem I hxh)
          (AddSubgroup.subset_closure ⟨-h, hS h hhS, h₀, hh₀S, rfl⟩)
    let e : G ⧸ I ≃ Bool :=
      { toFun := fun q => decide (q ≠ 0)
        invFun := fun b => if b then c₁ else 0
        left_inv := fun q => by
          rcases hqcases q with rfl | rfl
          · simp
          · simp [hc₁ne0]
        right_inv := fun b => by
          cases b <;> simp [hc₁ne0] }
    rw [AddSubgroup.index, Nat.card_congr e]
    simp
  exact ⟨hidx, hbipI, hU_top, hdisj, htwo⟩

end BipartiteHelpers

section Lemma41

variable {K : Type*} [Field K]

/-- The even-sum subgroup `I` generated by pairwise sums of elements of `gcdGenSet f D`. -/
noncomputable def evenGenSubgroup (f : K[X]) (D : Set K[X]) : AddSubgroup (PolyQuot f) :=
  AddSubgroup.closure
    {z : PolyQuot f | ∃ x ∈ gcdGenSet f D, ∃ y ∈ gcdGenSet f D, z = x + y}

lemma evenGenSubgroup_def (f : K[X]) (D : Set K[X]) :
    evenGenSubgroup f D = AddSubgroup.closure
      {z : PolyQuot f | ∃ x ∈ gcdGenSet f D, ∃ y ∈ gcdGenSet f D, z = x + y} := by
  unfold evenGenSubgroup; rfl

/-- The odd coset `I₁ = {x : ∃ h ∈ S_D, x - h ∈ evenGenSubgroup f D}`. -/
def oddGenSet (f : K[X]) (D : Set K[X]) : Set (PolyQuot f) :=
  {x : PolyQuot f | ∃ h ∈ gcdGenSet f D, x - h ∈ evenGenSubgroup f D}

lemma oddGenSet_def (f : K[X]) (D : Set K[X]) :
    oddGenSet f D = {x : PolyQuot f | ∃ h ∈ gcdGenSet f D, x - h ∈ evenGenSubgroup f D} := by
  unfold oddGenSet; rfl

@[simp]
lemma mem_oddGenSet {f : K[X]} {D : Set K[X]} {x : PolyQuot f} :
    x ∈ oddGenSet f D ↔ ∃ h ∈ gcdGenSet f D, x - h ∈ evenGenSubgroup f D := by
  rw [oddGenSet_def]; rfl

/-- For a connected bipartite gcd-graph `G_f(D)` (with `0 < f.natDegree` and proper monic
divisors `D`), `evenGenSubgroup f D` has index `2` and forms a bipartition with `oddGenSet f D`. -/
theorem lemma_connected_bipartite_part1 {f : K[X]} (hf : f.Monic) (hdeg : 0 < f.natDegree)
    {D : Set K[X]} (hD : ∀ d ∈ D, d ∈ properMonicDivisors f)
    (hconn : (gcdGraph f D).Connected) (hbip : (gcdGraph f D).IsBipartite) :
    (evenGenSubgroup f D).index = 2 ∧
      (gcdGraph f D).IsBipartiteWith (evenGenSubgroup f D : Set (PolyQuot f)) (oddGenSet f D) ∧
      (evenGenSubgroup f D : Set (PolyQuot f)) ∪ oddGenSet f D = Set.univ ∧
      Disjoint (evenGenSubgroup f D : Set (PolyQuot f)) (oddGenSet f D) := by
  have _ : Nontrivial (PolyQuot f) := polyQuot_nontrivial_of_natDegree_pos hf hdeg
  have hfnotD : f ∉ D := fun hfD => (mem_properMonicDivisors.mp (hD f hfD)).2.2 rfl
  have h0 : (0 : PolyQuot f) ∉ gcdGenSet f D := zero_notMem_gcdGenSet hf hfnotD
  rw [gcdGraph_def] at hconn hbip ⊢
  have hres := circulantGraph_bipartite_structure (fun _ => neg_mem_gcdGenSet_iff.mpr) h0
    hconn hbip
  rw [evenGenSubgroup_def, oddGenSet_def]
  exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1⟩

/-- When `G_f({1})` is connected, `evenGenSubgroup f D` is closed under multiplication by all
elements of `PolyQuot f`, hence forms an ideal. -/
theorem lemma_connected_bipartite_part2 {f : K[X]} (hf : f.Monic) (D : Set K[X])
    (hunit : (gcdGraph f {1}).Connected) :
    ∀ a : PolyQuot f, ∀ x ∈ evenGenSubgroup f D, a * x ∈ evenGenSubgroup f D := by
  have hunit_mul : ∀ u : (PolyQuot f)ˣ, ∀ x ∈ evenGenSubgroup f D,
      (u : PolyQuot f) * x ∈ evenGenSubgroup f D := by
    intro u x hx
    rw [evenGenSubgroup_def] at hx ⊢
    induction hx using AddSubgroup.closure_induction with
    | mem z hz =>
      rcases hz with ⟨a, ha, b, hb, rfl⟩
      rw [mul_add]
      refine AddSubgroup.subset_closure ⟨(u : PolyQuot f) * a, ?_, (u : PolyQuot f) * b, ?_, rfl⟩
      · rw [mem_gcdGenSet, polyGcdMod_mul_unit]; exact mem_gcdGenSet.mp ha
      · rw [mem_gcdGenSet, polyGcdMod_mul_unit]; exact mem_gcdGenSet.mp hb
    | zero => simp
    | add x y _ _ ihx ihy => rw [mul_add]; exact AddSubgroup.add_mem _ ihx ihy
    | neg x _ ihx =>
      rw [show (u : PolyQuot f) * -x = -((u : PolyQuot f) * x) by ring]
      exact AddSubgroup.neg_mem _ ihx
  have hgen1 : AddSubgroup.closure (gcdGenSet f {1}) = ⊤ :=
    (gcdGraph_connected_iff f {1}).mp hunit
  intro a x hx
  have ha : a ∈ AddSubgroup.closure (gcdGenSet f {1}) := by rw [hgen1]; trivial
  induction ha using AddSubgroup.closure_induction with
  | mem s hs =>
    rw [mem_gcdGenSet, Set.mem_singleton_iff, polyGcdMod_eq_one_iff_isUnit hf.ne_zero] at hs
    obtain ⟨u, rfl⟩ := hs
    exact hunit_mul u x hx
  | zero => simp
  | add a₁ a₂ _ _ ih₁ ih₂ => rw [add_mul]; exact AddSubgroup.add_mem _ ih₁ ih₂
  | neg a₁ _ ih₁ =>
    rw [show (-a₁) * x = -(a₁ * x) by ring]
    exact AddSubgroup.neg_mem _ ih₁

/-- When `G_f(D)` is connected and `G_f({1})` is disconnected (so `|K| = 2` and `X * (X + 1) ∣ f`),
the ideal generated by `mkQ f (X * (X + 1))` is contained in `evenGenSubgroup f D`. -/
theorem lemma_connected_bipartite_part3 [Finite K] {f : K[X]} (hf : f.Monic)
    (hdeg : 0 < f.natDegree) {D : Set K[X]} (hD : ∀ d ∈ D, d ∈ properMonicDivisors f)
    (hconn : (gcdGraph f D).Connected) (hnotunit : ¬ (gcdGraph f {1}).Connected) :
    (Ideal.span ({mkQ f (X * (X + 1))} : Set (PolyQuot f)) : Set (PolyQuot f)) ⊆
      (evenGenSubgroup f D : Set (PolyQuot f)) := by
  let _ : Fintype K := Fintype.ofFinite K
  obtain ⟨hcard, hdvd⟩ := (not_connected_unitary_iff hf).mp hnotunit
  have hDmon : ∀ d ∈ D, d ∈ monicDivisors f := fun d hd => by
    have hp := mem_properMonicDivisors.mp (hD d hd)
    exact mem_monicDivisors.mpr ⟨hp.1, hp.2.1⟩
  have h1 : (1 : K[X]) ∈ Ideal.span D := one_mem_span_of_connected hf hdeg hDmon hconn
  intro y hy
  rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hy
  obtain ⟨z, rfl⟩ := hy
  obtain ⟨q, rfl⟩ := mkQ_surjective f z
  rw [← map_mul, SetLike.mem_coe, evenGenSubgroup_def]
  exact mem_evenSum_of_dvd_X_mul_X_add_one hcard hf hdvd hDmon h1 (dvd_mul_right _ q)

end Lemma41

section IndexTwoIdeals

variable {K : Type*} [Field K]

/-- Every ideal of index `2` in `PolyQuot f` over a finite field `K` with `|K| = 2` is principal,
generated by `mkQ f X` or `mkQ f (X + 1)` with that generator dividing `f`. -/
private lemma exists_dvd_natDegree_one_of_ideal_index_two [Fintype K] (hcard : Fintype.card K = 2)
    {f : K[X]} (I : Ideal (PolyQuot f)) (hidx : I.toAddSubgroup.index = 2) :
    ∃ q : K[X], (q = X ∨ q = X + 1) ∧ q ∣ f ∧
      (I : Set (PolyQuot f)) = (Ideal.span ({mkQ f q} : Set (PolyQuot f)) : Set (PolyQuot f)) := by
  classical
  let φ : K[X] →+* PolyQuot f ⧸ I := (Ideal.Quotient.mk I).comp (mkQ f)
  have hsurj : Function.Surjective φ :=
    Ideal.Quotient.mk_surjective.comp (mkQ_surjective f)
  let P : Ideal K[X] := RingHom.ker φ
  have heqv : K[X] ⧸ P ≃+* PolyQuot f ⧸ I := RingHom.quotientKerEquivOfSurjective hsurj
  have hcardP : Nat.card (K[X] ⧸ P) = 2 := by
    rw [Nat.card_congr heqv.toEquiv]
    exact hidx
  have hPgen : P = Ideal.span {Submodule.IsPrincipal.generator P} :=
    (Submodule.IsPrincipal.span_singleton_generator P).symm
  set p₀ := Submodule.IsPrincipal.generator P
  have hp₀ne : p₀ ≠ 0 := by
    intro h0
    have hPbot : P = ⊥ := by rw [hPgen, h0, Ideal.span_singleton_eq_bot]
    have hinf : Infinite (K[X] ⧸ P) :=
      Infinite.of_injective (Ideal.Quotient.mk P) fun a b hab => by
        rw [Ideal.Quotient.eq, hPbot, Ideal.mem_bot, sub_eq_zero] at hab
        exact hab
    have h0card : Nat.card (K[X] ⧸ P) = 0 := Nat.card_eq_zero_of_infinite
    omega
  set q : K[X] := normalize p₀
  have hqmon : q.Monic := Polynomial.monic_normalize hp₀ne
  have hPq : P = Ideal.span {q} := by
    rw [hPgen]
    exact Ideal.span_singleton_eq_span_singleton.mpr (normalize_associated p₀).symm
  have hcardq : Nat.card (PolyQuot q) = 2 := by
    have heqvq : PolyQuot q ≃+* K[X] ⧸ P := Ideal.quotEquivOfEq hPq.symm
    rw [Nat.card_congr heqvq.toEquiv, hcardP]
  have hdegq : q.natDegree = 1 := by
    rw [natCard_polyQuot hqmon.ne_zero, hcard] at hcardq
    have hlt2 : q.natDegree < 2 := by
      by_contra hge2
      push Not at hge2
      have : 4 ≤ 2 ^ q.natDegree :=
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ q.natDegree := Nat.pow_le_pow_right (by norm_num) hge2
      omega
    have hne0 : q.natDegree ≠ 0 := by
      intro h0; rw [h0, pow_zero] at hcardq; omega
    omega
  have hqeq : q = X ∨ q = X + 1 := eq_X_or_X_add_one_of_monic_natDegree_one hcard hqmon hdegq
  have hqf : q ∣ f := by
    have hfP : f ∈ P := by
      change (Ideal.Quotient.mk I) (mkQ f f) = 0
      rw [mkQ_eq_zero_iff.mpr dvd_rfl, map_zero]
    rw [hPq, Ideal.mem_span_singleton] at hfP
    exact hfP
  have hIeq : (I : Set (PolyQuot f)) =
      (Ideal.span ({mkQ f q} : Set (PolyQuot f)) : Set (PolyQuot f)) := by
    ext u
    obtain ⟨r, rfl⟩ := mkQ_surjective f u
    simp only [SetLike.mem_coe, Ideal.mem_span_singleton]
    have hiff : mkQ f r ∈ I ↔ r ∈ P := by
      change mkQ f r ∈ I ↔ (Ideal.Quotient.mk I) (mkQ f r) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.symm
    rw [hiff, hPq, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨mkQ f t, map_mul (mkQ f) q t⟩
    · rintro ⟨v, hv⟩
      obtain ⟨t, rfl⟩ := mkQ_surjective f v
      rw [← map_mul, mkQ_eq_iff] at hv
      have hqt : q ∣ r - q * t := dvd_trans hqf hv
      have hsum : r = (r - q * t) + q * t := by ring
      rw [hsum]
      exact dvd_add hqt (dvd_mul_right q t)
  exact ⟨q, hqeq, hqf, hIeq⟩

/-- When `|K| = 2` and `q ∈ {X, X + 1}` divides `f` and divides no `d ∈ D`, `G_f(D)` is bipartite
with bipartition `(Ideal.span {mkQ f q}, (Ideal.span {mkQ f q})ᶜ)`. -/
private lemma isBipartite_of_card_two_linear_not_dvd [Fintype K] (hcard : Fintype.card K = 2)
    {f q : K[X]} (hqeq : q = X ∨ q = X + 1) (hqf : q ∣ f) {D : Set K[X]}
    (hndvd : ∀ d ∈ D, ¬ q ∣ d) :
    (gcdGraph f D).IsBipartite := by
  let A : Set (PolyQuot f) := (Ideal.span ({mkQ f q} : Set (PolyQuot f)) : Set (PolyQuot f))
  refine SimpleGraph.IsBipartiteWith.isBipartite (s := A) (t := Aᶜ)
    ⟨disjoint_compl_right, fun u v huv => ?_⟩
  rw [gcdGraph_adj] at huv
  have hdiff : u - v ∉ A := by
    intro hmem
    obtain ⟨p, hp⟩ := mkQ_surjective f (u - v)
    rw [← hp, polyGcdMod_mkQ] at huv
    rw [← hp] at hmem
    change mkQ f p ∈ Ideal.span ({mkQ f q} : Set (PolyQuot f)) at hmem
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨w, hw⟩ := hmem
    obtain ⟨t, rfl⟩ := mkQ_surjective f w
    rw [← map_mul, mkQ_eq_iff] at hw
    have hqp : q ∣ p := by
      have h1 : q ∣ p - q * t := dvd_trans hqf hw
      rw [show p = (p - q * t) + q * t by ring]
      exact dvd_add h1 (dvd_mul_right q t)
    exact hndvd (polyGcd p f) huv.2 (dvd_polyGcd hqp hqf)
  have hmemA_iff : ∀ x : PolyQuot f, x ∈ A ↔ projMap hqf x = 0 := by
    intro x
    obtain ⟨p, rfl⟩ := mkQ_surjective f x
    rw [projMap_mkQ, mkQ_eq_zero_iff]
    change mkQ f p ∈ Ideal.span ({mkQ f q} : Set (PolyQuot f)) ↔ q ∣ p
    rw [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨t, rfl⟩ := mkQ_surjective f w
      rw [← map_mul, mkQ_eq_iff] at hw
      rw [show p = (p - q * t) + q * t by ring]
      exact dvd_add (dvd_trans hqf hw) (dvd_mul_right q t)
    · rintro ⟨t, rfl⟩; exact ⟨mkQ f t, map_mul (mkQ f) q t⟩
  have hqelem : ∀ y : PolyQuot q, y = 0 ∨ y = 1 := by
    intro y
    have hqirr : Irreducible q := by
      rcases hqeq with rfl | rfl
      · exact Polynomial.irreducible_X
      · exact irreducible_X_add_one
    have hqdeg : q.natDegree = 1 := by
      rcases hqeq with rfl | rfl
      · exact Polynomial.natDegree_X
      · rw [← map_one C]; exact Polynomial.natDegree_X_add_C 1
    have _ : (Ideal.span ({q} : Set K[X])).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hqirr
    let _ : Field (PolyQuot q) := Ideal.Quotient.field _
    have _ : Finite (PolyQuot q) := polyQuot_finite hqirr.ne_zero
    let _ : Fintype (PolyQuot q) := Fintype.ofFinite (PolyQuot q)
    have hc2 : Fintype.card (PolyQuot q) = 2 := by
      rw [← Nat.card_eq_fintype_card, natCard_polyQuot hqirr.ne_zero, hcard, hqdeg, pow_one]
    exact eq_zero_or_one_of_card_two hc2 y
  by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
  · exfalso; apply hdiff; exact Ideal.sub_mem _ huA hvA
  · exact Or.inl ⟨huA, hvA⟩
  · exact Or.inr ⟨huA, hvA⟩
  · exfalso
    have hu1 : projMap hqf u = 1 := by
      rcases hqelem (projMap hqf u) with h0 | h1
      · exact absurd ((hmemA_iff u).mpr h0) huA
      · exact h1
    have hv1 : projMap hqf v = 1 := by
      rcases hqelem (projMap hqf v) with h0 | h1
      · exact absurd ((hmemA_iff v).mpr h0) hvA
      · exact h1
    apply hdiff
    rw [hmemA_iff, map_sub, hu1, hv1, sub_self]

end IndexTwoIdeals

section MainBipartiteTheorems

variable {K : Type*} [Field K]

/-- If `|K| ≠ 2` or `gcd(X * (X + 1), f) = 1`, then `G_f(D)` is not bipartite for any nonempty
set `D` of proper monic divisors of `f`. -/
theorem not_isBipartite_of_ne_two_or_coprime [Fintype K] {f : K[X]} (hf : f.Monic)
    {D : Set K[X]} (hDne : D.Nonempty) (hD : ∀ d ∈ D, d ∈ properMonicDivisors f)
    (hcond : Fintype.card K ≠ 2 ∨ polyGcd (X * (X + 1)) f = 1) :
    ¬ (gcdGraph f D).IsBipartite := by
  classical
  obtain ⟨d, hdD⟩ := hDne
  have hdprop := mem_properMonicDivisors.mp (hD d hdD)
  have hfnotD : f ∉ D := fun hfD => (mem_properMonicDivisors.mp (hD f hfD)).2.2 rfl
  by_cases hcard : Fintype.card K = 2
  · have hcop : polyGcd (X * (X + 1)) f = 1 := hcond.resolve_left (not_not.mpr hcard)
    intro hbip
    let g : K[X] := f / d
    have hdg : d * g = f := by
      obtain ⟨q, hq⟩ := hdprop.2.1
      change d * (f / d) = f
      rw [hq, mul_div_cancel_left₀ q hdprop.1.ne_zero]
    have hgmon : g.Monic := by
      have hlc : d.leadingCoeff * g.leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_mul, hdg, hf.leadingCoeff]
      rw [hdprop.1.leadingCoeff, one_mul] at hlc
      exact hlc
    have hgne1 : g ≠ 1 := fun h1 => hdprop.2.2 (by rw [← hdg, h1, mul_one])
    have hgdeg : 0 < g.natDegree := by
      by_contra h0
      push Not at h0
      have hd0 : g.natDegree = 0 := Nat.le_zero.mp h0
      have hC := Polynomial.eq_C_of_natDegree_eq_zero hd0
      have hlc : g.coeff 0 = 1 := by rw [← hd0]; exact hgmon.leadingCoeff
      exact hgne1 (by simpa [hlc] using hC)
    have hind_bip : ((gcdGraph f D).induce
        (Ideal.span ({mkQ f d} : Set (PolyQuot f)) : Set (PolyQuot f))).IsBipartite :=
      isBipartite_of_hom (SimpleGraph.Embedding.induce _).toHom hbip
    have hDg_bip : (gcdGraph g (idealDivisors d D)).IsBipartite :=
      isBipartite_of_hom (inducedIdealIso hf hdprop.1 hdprop.2.1 D).symm.toHom hind_bip
    have h1mem : (1 : K[X]) ∈ idealDivisors d D := by
      rw [mem_idealDivisors]; exact ⟨Polynomial.monic_one, by rwa [mul_one]⟩
    have hle : gcdGraph g {1} ≤ gcdGraph g (idealDivisors d D) := by
      intro u v huv
      rw [gcdGraph_adj] at huv ⊢
      exact ⟨huv.1, huv.2 ▸ h1mem⟩
    have hunit_bip : (gcdGraph g {1}).IsBipartite :=
      isBipartite_of_hom (SimpleGraph.Hom.ofLE hle) hDg_bip
    have hgf : g ∣ f := ⟨d, by rw [mul_comm, hdg]⟩
    have hndvd : ¬ (X : K[X]) * (X + 1) ∣ g := by
      intro hdiv
      have hdivf : (X : K[X]) * (X + 1) ∣ f := dvd_trans hdiv hgf
      have hgcd : (X : K[X]) * (X + 1) ∣ polyGcd (X * (X + 1)) f := dvd_polyGcd dvd_rfl hdivf
      rw [hcop] at hgcd
      have hle := Polynomial.natDegree_le_of_dvd hgcd one_ne_zero
      rw [natDegree_X_mul_X_add_one, Polynomial.natDegree_one] at hle; omega
    have hunit_conn : (gcdGraph g {1}).Connected := by
      by_contra hnot
      exact hndvd ((not_connected_unitary_iff hgmon).mp hnot).2
    have h1prop : ∀ e ∈ ({1} : Set K[X]), e ∈ properMonicDivisors g := by
      intro e he
      rw [Set.mem_singleton_iff] at he; subst he
      rw [mem_properMonicDivisors]
      exact ⟨Polynomial.monic_one, one_dvd g, hgne1.symm⟩
    have hpart1 := lemma_connected_bipartite_part1 hgmon hgdeg h1prop hunit_conn hunit_bip
    have hpart2 := lemma_connected_bipartite_part2 hgmon {1} hunit_conn
    let I : Ideal (PolyQuot g) :=
      { toAddSubmonoid := (evenGenSubgroup g {1}).toAddSubmonoid
        smul_mem' := fun a x hx => hpart2 a x hx }
    have hidx : I.toAddSubgroup.index = 2 := by
      have heq : I.toAddSubgroup = evenGenSubgroup g {1} := by ext x; rfl
      rw [heq]; exact hpart1.1
    obtain ⟨q, hqeq, hqg, _⟩ := exists_dvd_natDegree_one_of_ideal_index_two hcard I hidx
    have hqXX1 : q ∣ (X : K[X]) * (X + 1) := by
      rcases hqeq with rfl | rfl
      · exact dvd_mul_right X _
      · exact dvd_mul_left _ X
    have hq1 : q ∣ 1 := hcop ▸ dvd_polyGcd hqXX1 (dvd_trans hqg hgf)
    rcases hqeq with rfl | rfl
    · exact Polynomial.irreducible_X.not_isUnit (isUnit_of_dvd_one hq1)
    · exact irreducible_X_add_one.not_isUnit (isUnit_of_dvd_one hq1)
  · have hge3 : 3 ≤ Fintype.card K := by
      have hge2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
      omega
    have hlt : ({0, 1} : Finset K).card < (Finset.univ : Finset K).card := by
      rw [Finset.card_pair zero_ne_one, Finset.card_univ]; omega
    obtain ⟨α, _, hα⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hα
    have hunit_mul : ∀ c : K, c ≠ 0 → polyGcdMod f (mkQ f (C c * d)) = d := by
      intro c hc
      rw [map_mul]
      have hu : IsUnit (mkQ f (C c)) :=
        RingHom.isUnit_map (mkQ f) (RingHom.isUnit_map C (isUnit_iff_ne_zero.mpr hc))
      obtain ⟨v, hv⟩ := hu
      rw [← hv, polyGcdMod_mul_unit, polyGcdMod_mkQ, polyGcd_eq_self_of_dvd hdprop.1 hdprop.2.1]
    have h01 : (gcdGraph f D).Adj 0 (mkQ f d) := by
      rw [gcdGraph_adj_of_proper hf hfnotD, zero_sub, polyGcdMod_neg, polyGcdMod_mkQ,
        polyGcd_eq_self_of_dvd hdprop.1 hdprop.2.1]
      exact hdD
    have h02 : (gcdGraph f D).Adj 0 (mkQ f (C α * d)) := by
      rw [gcdGraph_adj_of_proper hf hfnotD, zero_sub, polyGcdMod_neg, hunit_mul α hα.1]
      exact hdD
    have h12 : (gcdGraph f D).Adj (mkQ f d) (mkQ f (C α * d)) := by
      rw [gcdGraph_adj_of_proper hf hfnotD, ← map_sub]
      have hsub : d - C α * d = C (1 - α) * d := by simp [sub_mul]
      rw [hsub, hunit_mul (1 - α) (sub_ne_zero.mpr (Ne.symm hα.2))]
      exact hdD
    exact not_isBipartite_of_triangle h01 h12 h02.symm

/-- Counterexample showing connectedness cannot be omitted in the partial-divisibility theorem:
over `ZMod 2`, `f = X ^ 2` and `D = {X}` satisfy `polyGcd (X * (X + 1)) f = X ∣ X`, yet
`G_f(D)` is bipartite (a disjoint union of two edges). -/
theorem thm_bipartite_partial_counterexample :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let f : (ZMod 2)[X] := X ^ 2
    let D : Set (ZMod 2)[X] := {X}
    (∀ d ∈ D, d ∈ properMonicDivisors f) ∧
      polyGcd (X * (X + 1)) f ≠ 1 ∧
      polyGcd (X * (X + 1)) f ≠ X * (X + 1) ∧
      polyGcd (X * (X + 1)) f ∣ X ∧
      (gcdGraph f D).IsBipartite := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  dsimp only
  let f : (ZMod 2)[X] := X ^ 2
  let D : Set (ZMod 2)[X] := {X}
  have hf : f.Monic := Polynomial.monic_X.pow 2
  have hgcdX : polyGcd ((X : (ZMod 2)[X]) * (X + 1)) f = X := by
    have h1 : X ∣ polyGcd (X * (X + 1)) f := dvd_polyGcd (dvd_mul_right X _) ⟨X, by ring⟩
    have hcop : IsCoprime (polyGcd (X * (X + 1)) f) (X + 1) := by
      refine (irreducible_X_add_one.coprime_iff_not_dvd.mpr fun hd => ?_).symm
      have hdX2 : (X + 1 : (ZMod 2)[X]) ∣ X ^ 2 := dvd_trans hd (polyGcd_dvd_right _ _)
      have hcopX : IsCoprime (X + 1 : (ZMod 2)[X]) (X ^ 2) :=
        isCoprime_X_X_add_one.symm.pow_right (n := 2)
      obtain ⟨a, b, hab⟩ := hcopX
      have hdiv1 : (X + 1 : (ZMod 2)[X]) ∣ a * (X + 1) + b * X ^ 2 :=
        dvd_add (dvd_mul_left _ a) (dvd_mul_of_dvd_right hdX2 b)
      rw [hab] at hdiv1
      exact irreducible_X_add_one.not_isUnit (isUnit_of_dvd_one hdiv1)
    have h2 : polyGcd (X * (X + 1)) f ∣ X := hcop.dvd_of_dvd_mul_right (polyGcd_dvd_left _ _)
    exact monic_eq_of_associated (polyGcd_monic_of_ne_zero hf.ne_zero) Polynomial.monic_X
      (associated_of_dvd_dvd h2 h1)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d hd; rw [Set.mem_singleton_iff] at hd; subst hd
    rw [mem_properMonicDivisors]
    refine ⟨Polynomial.monic_X, ⟨X, by ring⟩, fun h => ?_⟩
    have := congrArg Polynomial.natDegree h; simp at this
  · rw [hgcdX]; intro h; have := congrArg Polynomial.natDegree h; simp at this
  · rw [hgcdX]; intro h; have := congrArg Polynomial.natDegree h
    rw [Polynomial.natDegree_X, natDegree_X_mul_X_add_one] at this; omega
  · rw [hgcdX]
  · let c1 : PolyQuot f → ZMod 2 := fun u =>
      Quotient.liftOn u (fun p => p.coeff 1) (fun p q hpq => by
        obtain ⟨r, hr⟩ : f ∣ p - q :=
          Ideal.mem_span_singleton.mp (by simpa [Submodule.quotientRel_def] using hpq)
        have hc : (p - q).coeff 1 = 0 := by rw [hr, Polynomial.coeff_X_pow_mul']; simp
        exact sub_eq_zero.mp (by simpa using hc))
    have hc1_mkQ : ∀ p : (ZMod 2)[X], c1 (mkQ f p) = p.coeff 1 := fun _ => by rw [mkQ_def]; rfl
    let A : Set (PolyQuot f) := {u | c1 u = 0}
    refine SimpleGraph.IsBipartiteWith.isBipartite (s := A) (t := Aᶜ)
      ⟨disjoint_compl_right, fun u v huv => ?_⟩
    rw [gcdGraph_adj] at huv
    obtain ⟨p, rfl⟩ := mkQ_surjective f u
    obtain ⟨q, rfl⟩ := mkQ_surjective f v
    rw [← map_sub, polyGcdMod_mkQ, Set.mem_singleton_iff] at huv
    have hX : (X : (ZMod 2)[X]) ∣ p - q := huv.2 ▸ polyGcd_dvd_left (p - q) f
    have hnotX2 : ¬ (X : (ZMod 2)[X]) ^ 2 ∣ p - q := fun hdiv => by
      have := dvd_polyGcd hdiv dvd_rfl
      rw [huv.2] at this
      have hle := Polynomial.natDegree_le_of_dvd this Polynomial.X_ne_zero; simp at hle
    have hc0 : (p - q).coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]; exact dvd_X_iff_eval_zero.mp hX
    have hc1ne : (p - q).coeff 1 ≠ 0 := by
      intro h1
      apply hnotX2
      rw [Polynomial.X_pow_dvd_iff]; intro d hd
      rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl; exacts [hc0, h1]
    have hdiff : c1 (mkQ f p) ≠ c1 (mkQ f q) := by
      rw [hc1_mkQ, hc1_mkQ]
      intro heq; apply hc1ne; simp [heq]
    have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    change (c1 (mkQ f p) = 0 ∧ c1 (mkQ f q) ≠ 0) ∨ (c1 (mkQ f p) ≠ 0 ∧ c1 (mkQ f q) = 0)
    rcases h2 (c1 (mkQ f p)) with hp0 | hp1 <;> rcases h2 (c1 (mkQ f q)) with hq0 | hq1
    · exact absurd (hp0.trans hq0.symm) hdiff
    · exact Or.inl ⟨hp0, by rw [hq1]; decide⟩
    · exact Or.inr ⟨by rw [hp1]; decide, hq0⟩
    · exact absurd (hp1.trans hq1.symm) hdiff

/-- Unconditional sufficient condition in the partial-divisibility case: when `|K| = 2` and
`polyGcd (X * (X + 1)) f ∉ {1, X * (X + 1)}`, if `polyGcd (X * (X + 1)) f` divides no `d ∈ D`,
then `G_f(D)` is bipartite (without assuming connectedness). -/
theorem isBipartite_of_not_dvd_partial [Fintype K] (hcard : Fintype.card K = 2)
    {f : K[X]} (hf : f.Monic)
    (hpartial : polyGcd (X * (X + 1)) f ≠ 1 ∧ polyGcd (X * (X + 1)) f ≠ X * (X + 1))
    {D : Set K[X]} (hndvd : ∀ d ∈ D, ¬ polyGcd (X * (X + 1)) f ∣ d) :
    (gcdGraph f D).IsBipartite := by
  set q := polyGcd ((X : K[X]) * (X + 1)) f
  have hqmon : q.Monic := polyGcd_monic_of_ne_zero hf.ne_zero
  have hqeq : q = X ∨ q = X + 1 := by
    rcases eq_of_monic_dvd_X_mul_X_add_one hcard hqmon (polyGcd_dvd_left _ f) with
        h1 | hX | hX1 | hfull
    · exact absurd h1 hpartial.1
    · exact Or.inl hX
    · exact Or.inr hX1
    · exact absurd hfull hpartial.2
  exact isBipartite_of_card_two_linear_not_dvd hcard hqeq (polyGcd_dvd_right _ f) hndvd

/-- Sharp characterization of bipartiteness in the partial-divisibility case: for `|K| = 2`,
`polyGcd (X * (X + 1)) f ∉ {1, X * (X + 1)}`, and connected `G_f(D)`, `G_f(D)` is bipartite iff
`polyGcd (X * (X + 1)) f` divides no `d ∈ D`. -/
theorem isBipartite_iff_of_card_two_partial_dvd [Fintype K] (hcard : Fintype.card K = 2)
    {f : K[X]} (hf : f.Monic)
    (hpartial : polyGcd (X * (X + 1)) f ≠ 1 ∧ polyGcd (X * (X + 1)) f ≠ X * (X + 1))
    {D : Set K[X]} (hD : ∀ d ∈ D, d ∈ properMonicDivisors f)
    (hconn : (gcdGraph f D).Connected) :
    (gcdGraph f D).IsBipartite ↔ ∀ d ∈ D, ¬ polyGcd (X * (X + 1)) f ∣ d := by
  refine ⟨fun hbip d hd hqd => ?_, isBipartite_of_not_dvd_partial hcard hf hpartial⟩
  set q := polyGcd ((X : K[X]) * (X + 1)) f
  have hqmon : q.Monic := polyGcd_monic_of_ne_zero hf.ne_zero
  have hqeq : q = X ∨ q = X + 1 := by
    rcases eq_of_monic_dvd_X_mul_X_add_one hcard hqmon (polyGcd_dvd_left _ f) with
        h1 | hX | hX1 | hfull
    · exact absurd h1 hpartial.1
    · exact Or.inl hX
    · exact Or.inr hX1
    · exact absurd hfull hpartial.2
  have hqdeg : q.natDegree = 1 := by
    rcases hqeq with hqX | hqX1
    · rw [hqX]; exact Polynomial.natDegree_X
    · rw [hqX1, ← map_one C]; exact Polynomial.natDegree_X_add_C 1
  have hdeg : 0 < f.natDegree := by
    have hle : q.natDegree ≤ f.natDegree :=
      Polynomial.natDegree_le_of_dvd (polyGcd_dvd_right (X * (X + 1)) f) hf.ne_zero
    omega
  have hnotXX1 : ¬ (X : K[X]) * (X + 1) ∣ f := by
    intro hdiv
    apply hpartial.2
    have h1 : (X : K[X]) * (X + 1) ∣ q := dvd_polyGcd dvd_rfl hdiv
    have h2 : q ∣ X * (X + 1) := polyGcd_dvd_left _ f
    have hmonXX1 : ((X : K[X]) * (X + 1)).Monic := by
      rw [← map_one C]; exact Polynomial.monic_X.mul (Polynomial.monic_X_add_C 1)
    exact monic_eq_of_associated hqmon hmonXX1 (associated_of_dvd_dvd h2 h1)
  have hunit_conn : (gcdGraph f {1}).Connected := by
    by_contra hnot
    exact hnotXX1 ((not_connected_unitary_iff hf).mp hnot).2
  have hpart1 := lemma_connected_bipartite_part1 hf hdeg hD hconn hbip
  have hpart2 := lemma_connected_bipartite_part2 hf D hunit_conn
  let I : Ideal (PolyQuot f) :=
    { toAddSubmonoid := (evenGenSubgroup f D).toAddSubmonoid
      smul_mem' := fun a x hx => hpart2 a x hx }
  have hidx : I.toAddSubgroup.index = 2 := by
    have heq : I.toAddSubgroup = evenGenSubgroup f D := by ext x; rfl
    rw [heq]; exact hpart1.1
  obtain ⟨q', hq'eq, hq'f, hIeq⟩ := exists_dvd_natDegree_one_of_ideal_index_two hcard I hidx
  have hq'q : q' = q := by
    have hq'XX1 : q' ∣ (X : K[X]) * (X + 1) := by
      rcases hq'eq with rfl | rfl
      · exact dvd_mul_right X _
      · exact dvd_mul_left _ X
    have hq'dvdq : q' ∣ q := dvd_polyGcd hq'XX1 hq'f
    have hq'mon : q'.Monic := by
      rcases hq'eq with rfl | rfl
      · exact Polynomial.monic_X
      · rw [← map_one C]; exact Polynomial.monic_X_add_C 1
    have hqirr : Irreducible q := by
      rcases hqeq with hqX | hqX1
      · rw [hqX]; exact Polynomial.irreducible_X
      · rw [hqX1]; exact irreducible_X_add_one
    have hq'irr : Irreducible q' := by
      rcases hq'eq with rfl | rfl
      · exact Polynomial.irreducible_X
      · exact irreducible_X_add_one
    exact monic_eq_of_associated hq'mon hqmon (hq'irr.associated_of_dvd hqirr hq'dvdq)
  have hd_mem : mkQ f d ∈ (evenGenSubgroup f D : Set (PolyQuot f)) := by
    change mkQ f d ∈ (I : Set (PolyQuot f))
    rw [hIeq, hq'q, SetLike.mem_coe, Ideal.mem_span_singleton]
    obtain ⟨t, ht⟩ := hqd
    exact ⟨mkQ f t, by rw [ht, map_mul]⟩
  have h0_mem : (0 : PolyQuot f) ∈ (evenGenSubgroup f D : Set (PolyQuot f)) :=
    AddSubgroup.zero_mem _
  have hfnotD : f ∉ D := fun hfD => (mem_properMonicDivisors.mp (hD f hfD)).2.2 rfl
  have hdprop := mem_properMonicDivisors.mp (hD d hd)
  have hadj : (gcdGraph f D).Adj 0 (mkQ f d) := by
    rw [gcdGraph_adj_of_proper hf hfnotD, zero_sub, polyGcdMod_neg, polyGcdMod_mkQ,
      polyGcd_eq_self_of_dvd hdprop.1 hdprop.2.1]
    exact hd
  have hd_odd : mkQ f d ∈ oddGenSet f D := hpart1.2.1.mem_of_mem_adj h0_mem hadj
  exact Set.disjoint_left.mp hpart1.2.2.2 hd_mem hd_odd

/-- Bipartiteness criterion when `|K| = 2` and `X * (X + 1) ∣ f`: a connected gcd-graph `G_f(D)`
is bipartite iff `|D̄| = 2`, where `D̄ = {gcd(d, X * (X + 1)) : d ∈ D}`. -/
theorem isBipartite_iff_card_projDivisors_eq_two [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 2) {f : K[X]} (hf : f.Monic) (hdvd : X * (X + 1) ∣ f)
    {D : Finset K[X]} (hD : ∀ d ∈ D, d ∈ properMonicDivisors f)
    (hconn : (gcdGraph f (D : Set K[X])).Connected) :
    (gcdGraph f (D : Set K[X])).IsBipartite ↔
      (D.image (fun d => polyGcd d (X * (X + 1)))).card = 2 := by
  set g : K[X] := X * (X + 1)
  set Dbar : Finset K[X] := D.image (fun d => polyGcd d g)
  have hgne0 : g ≠ 0 := by
    change (X : K[X]) * (X + 1) ≠ 0
    rw [← map_one C]
    exact (Polynomial.monic_X.mul (Polynomial.monic_X_add_C 1)).ne_zero
  have hDmon : ∀ d ∈ D, d ∈ monicDivisors f := fun d hd => by
    have hp := mem_properMonicDivisors.mp (hD d hd)
    exact mem_monicDivisors.mpr ⟨hp.1, hp.2.1⟩
  have hge2 : 2 ≤ (Dbar.erase g).card :=
    (connected_projDivisors_X_mul_X_add_one_iff hcard D).mp
      ((connected_iff_of_card_two_dvd hcard hf hdvd hDmon).mp hconn).2
  have hdeg : 0 < f.natDegree := by
    have hle := Polynomial.natDegree_le_of_dvd hdvd hf.ne_zero
    rw [natDegree_X_mul_X_add_one] at hle; omega
  have hfnotD : f ∉ (D : Set K[X]) := fun hfD => (mem_properMonicDivisors.mp (hD f hfD)).2.2 rfl
  have hDbar_sub : Dbar ⊆ ({1, X, X + 1, g} : Finset K[X]) := by
    intro q hq
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hq
    have hmon : (polyGcd d g).Monic := polyGcd_monic_of_ne_zero hgne0
    rcases eq_of_monic_dvd_X_mul_X_add_one hcard hmon (polyGcd_dvd_right d g) with
        h1 | hX | hX1 | hfull
    · simp only [Finset.mem_insert, Finset.mem_singleton]; exact Or.inl h1
    · simp only [Finset.mem_insert, Finset.mem_singleton]; exact Or.inr (Or.inl hX)
    · simp only [Finset.mem_insert, Finset.mem_singleton]; exact Or.inr (Or.inr (Or.inl hX1))
    · simp only [Finset.mem_insert, Finset.mem_singleton]; exact Or.inr (Or.inr (Or.inr hfull))
  constructor
  · intro hbip
    have hnotunit : ¬ (gcdGraph f {1}).Connected :=
      (not_connected_unitary_iff hf).mpr ⟨hcard, hdvd⟩
    have hpart1 := lemma_connected_bipartite_part1 hf hdeg hD hconn hbip
    have hpart3 := lemma_connected_bipartite_part3 hf hdeg hD hconn hnotunit
    have hgnot : g ∉ Dbar := by
      intro hgmem
      obtain ⟨d, hdD, hdeq⟩ := Finset.mem_image.mp hgmem
      have hgd : g ∣ d := hdeq ▸ polyGcd_dvd_left d g
      have hdI : mkQ f d ∈ (evenGenSubgroup f (D : Set K[X]) : Set (PolyQuot f)) := by
        apply hpart3
        rw [SetLike.mem_coe, Ideal.mem_span_singleton]
        obtain ⟨t, ht⟩ := hgd
        exact ⟨mkQ f t, by rw [ht, map_mul]⟩
      have hdprop := mem_properMonicDivisors.mp (hD d hdD)
      have hadj : (gcdGraph f (D : Set K[X])).Adj 0 (mkQ f d) := by
        rw [gcdGraph_adj_of_proper hf hfnotD, zero_sub, polyGcdMod_neg, polyGcdMod_mkQ,
          polyGcd_eq_self_of_dvd hdprop.1 hdprop.2.1]
        exact hdD
      have hdodd := hpart1.2.1.mem_of_mem_adj (AddSubgroup.zero_mem _) hadj
      exact Set.disjoint_left.mp hpart1.2.2.2 hdI hdodd
    have hsub3 : Dbar ⊆ ({1, X, X + 1} : Finset K[X]) := by
      intro q hq
      have := hDbar_sub hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd hq hgnot
    have hcard_le3 : Dbar.card ≤ 3 :=
      le_trans (Finset.card_le_card hsub3) (by
        calc ({1, X, X + 1} : Finset K[X]).card ≤ ({X, X + 1} : Finset K[X]).card + 1 :=
              Finset.card_insert_le _ _
          _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
          _ = 3 := rfl)
    have hcard_ge2 : 2 ≤ Dbar.card := by
      rwa [Finset.erase_eq_of_notMem hgnot] at hge2
    by_contra hne2
    have hcard3 : Dbar.card = 3 := by omega
    have h1neX : (1 : K[X]) ≠ X := fun h => by
      have := congrArg Polynomial.natDegree h; simp at this
    have h1neX1 : (1 : K[X]) ≠ X + 1 := fun h => by
      have := congrArg Polynomial.natDegree h
      rw [Polynomial.natDegree_one, ← map_one C, Polynomial.natDegree_X_add_C] at this; omega
    have hXneX1 : (X : K[X]) ≠ X + 1 := fun h => by
      have := congrArg (fun r => r.eval 0) h; simp at this
    have hcard_rhs : ({1, X, X + 1} : Finset K[X]).card = 3 := by
      simp [h1neX, h1neX1, hXneX1]
    have heq3 : Dbar = {1, X, X + 1} := Finset.eq_of_subset_of_card_le hsub3 (by omega)
    have h1in : (1 : K[X]) ∈ Dbar := heq3 ▸ by simp
    have hXin : (X : K[X]) ∈ Dbar := heq3 ▸ by simp
    have hX1in : (X + 1 : K[X]) ∈ Dbar := heq3 ▸ by simp
    obtain ⟨d₁, hd₁D, hd₁eq⟩ := Finset.mem_image.mp h1in
    obtain ⟨d₂, hd₂D, hd₂eq⟩ := Finset.mem_image.mp hXin
    obtain ⟨d₃, hd₃D, hd₃eq⟩ := Finset.mem_image.mp hX1in
    have hmem_gen : ∀ d ∈ D, mkQ f d ∈ gcdGenSet f (D : Set K[X]) := fun d hd => by
      have hp := mem_properMonicDivisors.mp (hD d hd)
      rw [mem_gcdGenSet, polyGcdMod_mkQ, polyGcd_eq_self_of_dvd hp.1 hp.2.1]; exact hd
    have hsum0 : mkQ g (d₁ + d₂ + d₃) = 0 := by
      rw [map_add, map_add, ← mkQ_polyGcd_X_mul_X_add_one hcard d₁,
        ← mkQ_polyGcd_X_mul_X_add_one hcard d₂, ← mkQ_polyGcd_X_mul_X_add_one hcard d₃,
        hd₁eq, hd₂eq, hd₃eq, ← map_add, ← map_add]
      have hpoly : (1 : K[X]) + X + (X + 1) = (1 + 1) + (X + X) := by ring
      rw [hpoly, map_add, map_add, map_add,
        polyQuot_add_self_eq_zero_of_card_two hcard g (mkQ g 1),
        polyQuot_add_self_eq_zero_of_card_two hcard g (mkQ g X), add_zero]
    have hsumI : mkQ f (d₁ + d₂ + d₃) ∈ (evenGenSubgroup f (D : Set K[X]) : Set (PolyQuot f)) := by
      apply hpart3
      rw [SetLike.mem_coe, Ideal.mem_span_singleton]
      obtain ⟨t, ht⟩ := mkQ_eq_zero_iff.mp hsum0
      exact ⟨mkQ f t, by rw [ht, map_mul]⟩
    have h12I : mkQ f d₁ + mkQ f d₂ ∈ evenGenSubgroup f (D : Set K[X]) := by
      rw [evenGenSubgroup_def]
      exact AddSubgroup.subset_closure ⟨mkQ f d₁, hmem_gen d₁ hd₁D, mkQ f d₂, hmem_gen d₂ hd₂D, rfl⟩
    have hd₃I : mkQ f d₃ ∈ (evenGenSubgroup f (D : Set K[X]) : Set (PolyQuot f)) := by
      have hsub : mkQ f d₃ = mkQ f (d₁ + d₂ + d₃) - (mkQ f d₁ + mkQ f d₂) := by
        simp only [map_add]; abel
      rw [hsub]
      exact AddSubgroup.sub_mem _ hsumI h12I
    have hd₃prop := mem_properMonicDivisors.mp (hD d₃ hd₃D)
    have hadj : (gcdGraph f (D : Set K[X])).Adj 0 (mkQ f d₃) := by
      rw [gcdGraph_adj_of_proper hf hfnotD, zero_sub, polyGcdMod_neg, polyGcdMod_mkQ,
        polyGcd_eq_self_of_dvd hd₃prop.1 hd₃prop.2.1]
      exact hd₃D
    have hd₃odd := hpart1.2.1.mem_of_mem_adj (AddSubgroup.zero_mem _) hadj
    exact Set.disjoint_left.mp hpart1.2.2.2 hd₃I hd₃odd
  · intro hcard2
    have hgnot : g ∉ Dbar := by
      intro hgmem
      have hlt : (Dbar.erase g).card < Dbar.card := Finset.card_erase_lt_of_mem hgmem
      omega
    have hsub3 : Dbar ⊆ ({1, X, X + 1} : Finset K[X]) := by
      intro q hq
      have := hDbar_sub hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd hq hgnot
    by_cases hXnot : (X : K[X]) ∉ Dbar
    · refine isBipartite_of_card_two_linear_not_dvd hcard (Or.inl rfl)
        (dvd_trans (dvd_mul_right X _) hdvd) fun d hd hXd => ?_
      have hmem : polyGcd d g ∈ Dbar := Finset.mem_image_of_mem _ hd
      have hXdiv : (X : K[X]) ∣ polyGcd d g := dvd_polyGcd hXd (dvd_mul_right X _)
      have hcases := hsub3 hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcases
      rcases hcases with h1 | hX | hX1
      · rw [h1] at hXdiv; exact Polynomial.irreducible_X.not_isUnit (isUnit_of_dvd_one hXdiv)
      · exact hXnot (hX ▸ hmem)
      · rw [hX1] at hXdiv
        have h1 : (X : K[X]) ∣ 1 := by simpa using dvd_sub hXdiv (dvd_refl X)
        exact Polynomial.irreducible_X.not_isUnit (isUnit_of_dvd_one h1)
    · push Not at hXnot
      by_cases hX1not : (X + 1 : K[X]) ∉ Dbar
      · refine isBipartite_of_card_two_linear_not_dvd hcard (Or.inr rfl)
          (dvd_trans (dvd_mul_left _ X) hdvd) fun d hd hX1d => ?_
        have hmem : polyGcd d g ∈ Dbar := Finset.mem_image_of_mem _ hd
        have hX1div : (X : K[X]) + 1 ∣ polyGcd d g := dvd_polyGcd hX1d (dvd_mul_left _ X)
        have hcases := hsub3 hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hcases
        rcases hcases with h1 | hX | hX1
        · rw [h1] at hX1div; exact irreducible_X_add_one.not_isUnit (isUnit_of_dvd_one hX1div)
        · rw [hX] at hX1div
          have h1 : (X : K[X]) + 1 ∣ 1 := by
            have := dvd_sub (dvd_refl ((X : K[X]) + 1)) hX1div
            simpa using this
          exact irreducible_X_add_one.not_isUnit (isUnit_of_dvd_one h1)
        · exact hX1not (hX1 ▸ hmem)
      · push Not at hX1not
        have hXneX1 : (X : K[X]) ≠ X + 1 := fun h => by
          have := congrArg (fun r => r.eval 0) h; simp at this
        have hpair_sub : ({X, X + 1} : Finset K[X]) ⊆ Dbar := by
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl; exacts [hXnot, hX1not]
        have hDbar_eq : Dbar = {X, X + 1} :=
          (Finset.eq_of_subset_of_card_le hpair_sub (by rw [hcard2, Finset.card_pair hXneX1])).symm
        let φ := projMap hdvd
        let A : Set (PolyQuot f) := {u | φ u = 0 ∨ φ u = 1}
        refine SimpleGraph.IsBipartiteWith.isBipartite (s := A) (t := Aᶜ)
          ⟨disjoint_compl_right, fun u v huv => ?_⟩
        rw [gcdGraph_adj] at huv
        have hdiff : φ (u - v) ≠ 0 ∧ φ (u - v) ≠ 1 := by
          obtain ⟨p, hp⟩ := mkQ_surjective f (u - v)
          rw [← hp, polyGcdMod_mkQ] at huv
          have hmem : polyGcd p g ∈ Dbar := by
            rw [← polyGcd_polyGcd_of_dvd hdvd p]
            exact Finset.mem_image_of_mem _ huv.2
          rw [hDbar_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
          have hφeq : φ (u - v) = mkQ g (polyGcd p g) := by
            rw [← hp, projMap_mkQ, mkQ_polyGcd_X_mul_X_add_one hcard p]
          rw [hφeq]
          rcases hmem with hX | hX1
          · rw [hX]
            refine ⟨fun h0 => ?_, fun h1 => ?_⟩
            · rw [mkQ_eq_zero_iff] at h0
              have hle := Polynomial.natDegree_le_of_dvd h0 Polynomial.X_ne_zero
              rw [natDegree_X_mul_X_add_one, Polynomial.natDegree_X] at hle; omega
            · rw [← map_one (mkQ g), mkQ_eq_iff] at h1
              have hne : (X : K[X]) - 1 ≠ 0 := by
                rw [← map_one C]; exact (Polynomial.monic_X_sub_C 1).ne_zero
              have hle := Polynomial.natDegree_le_of_dvd h1 hne
              rw [natDegree_X_mul_X_add_one, ← map_one C, Polynomial.natDegree_X_sub_C] at hle
              omega
          · rw [hX1]
            refine ⟨fun h0 => ?_, fun h1 => ?_⟩
            · rw [mkQ_eq_zero_iff] at h0
              have hne : (X : K[X]) + 1 ≠ 0 := by
                rw [← map_one C]; exact (Polynomial.monic_X_add_C 1).ne_zero
              have hle := Polynomial.natDegree_le_of_dvd h0 hne
              rw [natDegree_X_mul_X_add_one, ← map_one C, Polynomial.natDegree_X_add_C] at hle
              omega
            · rw [← map_one (mkQ g), mkQ_eq_iff] at h1
              have hsub : (X : K[X]) + 1 - 1 = X := by ring
              rw [hsub] at h1
              have hle := Polynomial.natDegree_le_of_dvd h1 Polynomial.X_ne_zero
              rw [natDegree_X_mul_X_add_one, Polynomial.natDegree_X] at hle; omega
        by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
        · exfalso
          rw [map_sub] at hdiff
          rcases huA with hu0 | hu1 <;> rcases hvA with hv0 | hv1
          · exact hdiff.1 (by rw [hu0, hv0, sub_zero])
          · exact hdiff.2 (by
              rw [hu0, hv1, zero_sub]
              exact (eq_neg_iff_add_eq_zero.mpr
                (polyQuot_add_self_eq_zero_of_card_two hcard g 1)).symm)
          · exact hdiff.2 (by rw [hu1, hv0, sub_zero])
          · exact hdiff.1 (by rw [hu1, hv1, sub_self])
        · exact Or.inl ⟨huA, hvA⟩
        · exact Or.inr ⟨huA, hvA⟩
        · exfalso
          have hnotA : ∀ w, w ∉ A → φ w = mkQ g X ∨ φ w = mkQ g (X + 1) := by
            intro w hw
            rcases polyQuot_X_mul_X_add_one_cases hcard (φ w) with h0 | h1 | hX | hX1
            · exact absurd (Or.inl h0) hw
            · exact absurd (Or.inr h1) hw
            · exact Or.inl hX
            · exact Or.inr hX1
          rw [map_sub] at hdiff
          rcases hnotA u huA with huX | huX1 <;> rcases hnotA v hvA with hvX | hvX1
          · exact hdiff.1 (by rw [huX, hvX, sub_self])
          · exact hdiff.2 (by
              rw [huX, hvX1, ← map_sub]
              have hsub : (X : K[X]) - (X + 1) = -1 := by ring
              rw [hsub, map_neg, map_one]
              exact (eq_neg_iff_add_eq_zero.mpr
                (polyQuot_add_self_eq_zero_of_card_two hcard g 1)).symm)
          · exact hdiff.2 (by
              rw [huX1, hvX, ← map_sub]
              have hsub : (X : K[X]) + 1 - X = 1 := by ring
              rw [hsub, map_one])
          · exact hdiff.1 (by rw [huX1, hvX1, sub_self])

end MainBipartiteTheorems

section IntegerGcdGraphBipartite

/-- Characterization of bipartite integer gcd-graphs (`icgGraph n D`): for `n ≥ 2` and a set
`D` of proper divisors of `n` with `gcd(D) = 1`, `icgGraph n D` is bipartite iff `2 ∣ n` and
every `d ∈ D` is odd. -/
theorem icgGraph_isBipartite_iff {n : ℕ} [NeZero n] (hn : 2 ≤ n) {D : Finset ℕ}
    (hD : ∀ d ∈ D, d ∣ n ∧ d ≠ n) (hgcd : D.gcd id = 1) :
    (SimpleGraph.icgGraph n (D : Set ℕ)).IsBipartite ↔ 2 ∣ n ∧ ∀ d ∈ D, ¬ 2 ∣ d := by
  classical
  constructor
  · intro hbip
    let S : Set (ZMod n) := {z : ZMod n | Nat.gcd z.val n ∈ D}
    have hcirc : SimpleGraph.icgGraph n (D : Set ℕ) = SimpleGraph.circulantGraph S :=
      SimpleGraph.icgGraph_eq_circulantGraph n (D : Set ℕ)
    have hSsym : ∀ z ∈ S, -z ∈ S := by
      intro z hz
      change Nat.gcd (-z).val n ∈ D
      have hgcd_neg : Nat.gcd (-z).val n = Nat.gcd z.val n := by
        by_cases hz0 : z.val = 0
        · have hz' : z = 0 := (ZMod.val_eq_zero z).mp hz0
          simp [hz']
        · have hlt : z.val < n := ZMod.val_lt z
          have hval : (-z).val = n - z.val := by
            rw [ZMod.neg_val' z, Nat.mod_eq_of_lt (by omega)]
          rw [hval]
          refine Nat.dvd_antisymm ?_ ?_
          · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
            have h1 := Nat.dvd_sub (Nat.gcd_dvd_right (n - z.val) n)
              (Nat.gcd_dvd_left (n - z.val) n)
            rwa [Nat.sub_sub_self (le_of_lt hlt)] at h1
          · exact Nat.dvd_gcd (Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
              (Nat.gcd_dvd_right _ _)
      rw [hgcd_neg]; exact hz
    have h0notS : (0 : ZMod n) ∉ S := by
      intro h0
      change Nat.gcd (0 : ZMod n).val n ∈ D at h0
      simp only [ZMod.val_zero, Nat.gcd_zero_left] at h0
      exact (hD n h0).2 rfl
    have hd_memS : ∀ d ∈ D, (d : ZMod n) ∈ S := by
      intro d hd
      change Nat.gcd (d : ZMod n).val n ∈ D
      have hdn := hD d hd
      have hlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdn.1) hdn.2
      rw [ZMod.val_natCast_of_lt hlt, Nat.gcd_eq_left hdn.1]
      exact hd
    have hconn : (SimpleGraph.circulantGraph S).Connected := by
      rw [circulantGraph_connected_iff hSsym, eq_top_iff]
      have h1int : (1 : ℤ) ∈ Ideal.span ((fun d : ℕ => (d : ℤ)) '' (D : Set ℕ)) := by
        let J : Ideal ℤ := Ideal.span ((fun d : ℕ => (d : ℤ)) '' (D : Set ℕ))
        have hprin : J = Ideal.span {Submodule.IsPrincipal.generator J} :=
          (Submodule.IsPrincipal.span_singleton_generator J).symm
        set g := Submodule.IsPrincipal.generator J
        have hg_dvd : g.natAbs ∣ D.gcd id := by
          refine Finset.dvd_gcd fun d hd => ?_
          have hdJ : (d : ℤ) ∈ Ideal.span {g} := by
            rw [← hprin]; exact Ideal.subset_span ⟨d, hd, rfl⟩
          exact Int.natAbs_dvd_natAbs.mpr (Ideal.mem_span_singleton.mp hdJ)
        rw [hgcd] at hg_dvd
        have hgu : IsUnit g := Int.isUnit_iff_natAbs_eq.mpr (Nat.dvd_one.mp hg_dvd)
        have h1g : (1 : ℤ) ∈ Ideal.span {g} :=
          Ideal.mem_span_singleton.mpr (isUnit_iff_dvd_one.mp hgu)
        rwa [← hprin] at h1g
      rw [Ideal.span, Submodule.mem_span_set] at h1int
      obtain ⟨c, hc_supp, hc_sum⟩ := h1int
      have h1mem : (1 : ZMod n) ∈ AddSubgroup.closure S := by
        have h1eq : (1 : ZMod n) = ∑ x ∈ c.support, (c x : ZMod n) * (x : ZMod n) := by
          have := congrArg (Int.cast (R := ZMod n)) hc_sum
          simp only [Finsupp.sum, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_one] at this
          exact this.symm
        rw [h1eq]
        refine AddSubgroup.sum_mem _ fun x hx => ?_
        obtain ⟨d, hdD, rfl⟩ := hc_supp hx
        have hmul : (c (d : ℤ) : ZMod n) * ((d : ℤ) : ZMod n) = c (d : ℤ) • (d : ZMod n) := by
          simp [zsmul_eq_mul]
        rw [hmul]
        exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (hd_memS d hdD)) _
      intro x _
      have hx : x = x.val • (1 : ZMod n) := by simp
      rw [hx]
      exact AddSubgroup.nsmul_mem _ h1mem x.val
    have _ : Nontrivial (ZMod n) := by
      have _ : Fact (1 < n) := ⟨by omega⟩
      infer_instance
    rw [hcirc] at hbip
    obtain ⟨hidx, hbipI, _, hdisj, htwo⟩ :=
      circulantGraph_bipartite_structure hSsym h0notS hconn hbip
    set I : AddSubgroup (ZMod n) := AddSubgroup.closure {z : ZMod n | ∃ x ∈ S, ∃ y ∈ S, z = x + y}
    have h2n : 2 ∣ n := by
      have hmul := I.card_mul_index
      rw [hidx, Nat.card_zmod n] at hmul
      exact ⟨Nat.card I, by omega⟩
    refine ⟨h2n, fun d hd h2d => ?_⟩
    obtain ⟨k, hk⟩ := h2d
    have hdI : (d : ZMod n) ∈ I := by
      have h21 : (2 : ZMod n) ∈ I := by simpa using htwo (1 : ZMod n)
      have heq : (d : ZMod n) = k • (2 : ZMod n) := by
        rw [hk, Nat.cast_mul, Nat.cast_ofNat, nsmul_eq_mul, mul_comm]
      rw [heq]
      exact AddSubgroup.nsmul_mem I h21 k
    have hdne0 : (d : ZMod n) ≠ 0 := fun h0 => h0notS (h0 ▸ hd_memS d hd)
    have hadj : (SimpleGraph.circulantGraph S).Adj 0 (d : ZMod n) := by
      change (0 : ZMod n) ≠ (d : ZMod n) ∧ ((0 : ZMod n) - d ∈ S ∨ (d : ZMod n) - 0 ∈ S)
      exact ⟨hdne0.symm, Or.inr (by simpa using hd_memS d hd)⟩
    have hdodd := hbipI.mem_of_mem_adj (AddSubgroup.zero_mem I) hadj
    exact Set.disjoint_left.mp hdisj hdI hdodd
  · rintro ⟨h2n, hodd⟩
    let φ : ZMod n →+* ZMod 2 := ZMod.castHom h2n (ZMod 2)
    let A : Set (ZMod n) := {x | φ x = 0}
    refine SimpleGraph.IsBipartiteWith.isBipartite (s := A) (t := Aᶜ)
      ⟨disjoint_compl_right, fun x y hxy => ?_⟩
    rw [SimpleGraph.icgGraph_adj] at hxy
    have hdiff : φ (x - y) ≠ 0 := by
      intro h0
      have h2val : 2 ∣ (x - y).val := by
        have hcast : ((x - y).val : ZMod 2) = 0 := by
          have : φ ((x - y).val : ZMod n) = ((x - y).val : ZMod 2) := map_natCast φ _
          rw [← this, ZMod.natCast_zmod_val, h0]
        exact (ZMod.natCast_eq_zero_iff (x - y).val 2).mp hcast
      exact hodd _ hxy.2 (Nat.dvd_gcd h2val h2n)
    have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    change (φ x = 0 ∧ φ y ≠ 0) ∨ (φ x ≠ 0 ∧ φ y = 0)
    rw [map_sub] at hdiff
    rcases h2 (φ x) with hx0 | hx1 <;> rcases h2 (φ y) with hy0 | hy1
    · exact absurd (by rw [hx0, hy0, sub_zero]) hdiff
    · exact Or.inl ⟨hx0, by rw [hy1]; decide⟩
    · exact Or.inr ⟨by rw [hx1]; decide, hy0⟩
    · exact absurd (by rw [hx1, hy1, sub_self]) hdiff

end IntegerGcdGraphBipartite

end Papers.arxiv_2409_01929
