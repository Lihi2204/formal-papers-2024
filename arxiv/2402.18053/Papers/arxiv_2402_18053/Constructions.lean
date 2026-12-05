module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Kritschgau, tahda queer, Cyrus
   Young, Wohua Zhou, "Note on vertex disjoint rainbow triangles in edge-colored graphs",
   arXiv:2402.18053, https://arxiv.org/abs/2402.18053. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_18053.Defs

/-!
# Lower Bound Constructions and Counterexample to the L. Li–X. Li Conjecture

This module formalizes Section 2 of `arXiv:2402.18053` (Kritschgau, queer,
Young, Zhou), constructing proper-`mK₃`-free complete graphs and disproving the L. Li–X. Li
conjecture.

## Main declarations

- `gallaiTn`: the Gallai coloring `Tₙ` on `⊤ : SimpleGraph (Fin n)` with `n - 1` colors and no
  rainbow triangle (`not_hasProperMK3_one_gallaiTn`, `not_hasRainbowClique_three_gallaiTn`,
  `card_colorFinset_gallaiTn`, `card_edgeFinset_add_card_colorFinset_gallaiTn`).
- `liLiConjecture`: the L. Li–X. Li conjecture (`liLiConjecture_def`, `liLiConjecture_iff_fin`).
- `liLiConstruction`: L. Li and X. Li's proper-`mK₃`-free construction with `n + 6m - 7` colors
  for `n ≥ 5m - 4` (`card_colorFinset_liLiConstruction`, `not_hasProperMK3_liLiConstruction`).
- `sharpMK3Construction`: Construction `con: m>1`, matching `Tₙ` at `m = 1`, using
  `m * n - (m + 1).choose 2` colors for `1 ≤ m ≤ n`, and admitting no proper `mK₃`
  (`card_colorFinset_sharpMK3Construction`, `not_hasProperMK3_sharpMK3Construction`).
- `not_liLiConjecture`: disproof of `liLiConjecture`, including the general family
  `liLiBound_le_sharpMK3` (`m ≥ 2`, `n ≥ 5m`) and the concrete `(n, m) = (10, 2)` witness
  `counterexample_liLiConjecture_ten_two`.
- `joinTuranRainbowConstruction`: the third proper-`mK₃`-free construction (join of `T_{n-3m+1}`
  and rainbow `K_{3m-1}` with one shared cross color), using `n - 3m + (3m - 1).choose 2 + 1`
  colors for `n ≥ 3m` and strictly beating `sharpMK3Construction` for `m ≥ 2`, `3m ≤ n < 5m - 2`
  (`card_colorFinset_joinTuranRainbowConstruction`,
  `not_hasProperMK3_joinTuranRainbowConstruction`, `sharpMK3_lt_joinTuranRainbow`).

## Source correspondence

Corresponds to Section 2 of `arXiv:2402.18053`:
- `Tₙ` (`gallaiTn`), its triangle-freeness, and `e(Tₙ) + c(Tₙ) = n.choose 2 + n - 1`.
- L. Li–X. Li's conjecture (`liLiConjecture`) and construction (`liLiConstruction`).
- Construction 2.1 (`sharpMK3Construction`) and disproof of L. Li–X. Li's conjecture
  (`not_liLiConjecture`).
- Third construction for `n < 5m - 2` (`joinTuranRainbowConstruction`) and color comparison.

## Formalization notes

- In Section 2 (`paper.tex`), the justification for why Construction 2.1 exceeds L. Li–X. Li's
  construction writes `n.choose 2 + m * n - (m + 1).choose 2 > n.choose 2 + n + 6 * m - 7` for
  `m > 1` and `n ≥ 7 + m / 2`. At the boundary `2 * n = 14 + m` (e.g., `(m, n) = (2, 8)`, verified
  in `sharpMK3_eq_liLi_two_eight`), both sides are equal (`41 = 41`). Non-strict inequality holds
  for `14 + m ≤ 2 * n` (`sharpMK3_ge_liLi_of_le`), and strict inequality holds for `14 + m < 2 * n`
  (`sharpMK3_gt_liLi_of_lt`), which covers all `m ≥ 2` and `n ≥ 5 * m`.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2402_18053

section PairCounting

private def topPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range n).filter fun p ↦ p.1 < p.2

private lemma mem_topPairs {n : ℕ} {p : ℕ × ℕ} :
    p ∈ topPairs n ↔ p.1 < n ∧ p.2 < n ∧ p.1 < p.2 := by
  simp only [topPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; tauto

private lemma card_topPairs (n : ℕ) : #(topPairs n) = n.choose 2 := by
  induction n with
  | zero => simp [topPairs]
  | succ n ih =>
    have hsplit : topPairs (n + 1) =
        topPairs n ∪ (Finset.range n).image (fun a ↦ (a, n)) := by
      ext ⟨a, b⟩
      simp only [mem_topPairs, Finset.mem_union, Finset.mem_image, Finset.mem_range,
        Prod.mk.injEq]
      refine ⟨fun ⟨ha, hb, hab⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hb).elim
          (fun hb' ↦ Or.inl ⟨by omega, hb', hab⟩) (fun hb' ↦ Or.inr ⟨a, by omega, rfl, hb'.symm⟩),
        ?_⟩
      rintro (⟨ha, hb, hab⟩ | ⟨x, hx, rfl, rfl⟩)
      · exact ⟨Nat.lt_succ_of_lt ha, Nat.lt_succ_of_lt hb, hab⟩
      · exact ⟨Nat.lt_succ_of_lt hx, Nat.lt_succ_self n, hx⟩
    have hdisj : Disjoint (topPairs n) ((Finset.range n).image (fun a ↦ (a, n))) := by
      rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
      rw [mem_topPairs] at h1; rw [Finset.mem_image] at h2
      obtain ⟨_, _, hxy⟩ := h2; have : b = n := congrArg Prod.snd hxy.symm; omega
    have hinj : Function.Injective (fun a : ℕ ↦ (a, n)) := fun _ _ h ↦ congrArg Prod.fst h
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih, Finset.card_image_of_injective _ hinj,
      Finset.card_range, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma image_topPairs_fst (k : ℕ) : (topPairs k).image Prod.fst = Finset.range (k - 1) := by
  ext r; simp only [Finset.mem_image, mem_topPairs, Prod.exists, Finset.mem_range]
  exact ⟨fun ⟨_, _, ⟨_, hb, hab⟩, h⟩ ↦ by omega,
    fun hr ↦ ⟨r, r + 1, ⟨by omega, by omega, by omega⟩, rfl⟩⟩

private lemma image_filter_lt_eq_range {n k : ℕ} (hk : k ≤ n) (f : ℕ → ℕ → ℕ)
    (hf : ∀ a b, a < b → b < k → f a b = a) :
    ((topPairs n).filter fun p ↦ p.2 < k).image (fun p ↦ f p.1 p.2) = Finset.range (k - 1) := by
  rw [← image_topPairs_fst k]; ext r
  simp only [Finset.mem_image, Finset.mem_filter, mem_topPairs, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨⟨_, _, hab⟩, hb⟩, h⟩ ↦ ⟨a, b, ⟨hab.trans hb, hb, hab⟩,
      (hf a b hab hb).symm.trans h⟩,
    fun ⟨a, b, ⟨ha, hb, hab⟩, h⟩ ↦ ⟨a, b, ⟨⟨ha.trans_le hk, hb.trans_le hk, hab⟩, hb⟩,
      (hf a b hab hb).trans h⟩⟩

private lemma colorFinset_eq_image_topPairs {n : ℕ}
    {C : (⊤ : SimpleGraph (Fin n)).EdgeLabeling ℕ} (f : ℕ → ℕ → ℕ)
    (hC : ∀ (i j : Fin n) (h : i ≠ j), i < j → C.get i j h = f i.1 j.1) :
    C.colorFinset = (topPairs n).image fun p ↦ f p.1 p.2 := by
  ext r
  simp only [EdgeLabeling.mem_colorFinset_iff, EdgeLabeling.mem_colorSet_iff, Finset.mem_image,
    mem_topPairs, Prod.exists]
  constructor
  · rintro ⟨⟨e, he⟩, rfl⟩; induction e using Sym2.ind with | _ i j =>
    change i ≠ j at he; rcases lt_or_gt_of_ne he with hij | hji
    · exact ⟨i.1, j.1, ⟨i.2, j.2, hij⟩, (hC i j he hij).symm⟩
    · have hcomm : C ⟨s(i, j), he⟩ = C.get j i he.symm := by
        simp [EdgeLabeling.get_eq, Sym2.eq_swap]
      exact ⟨j.1, i.1, ⟨j.2, i.2, hji⟩, hcomm.symm ▸ (hC j i he.symm hji).symm⟩
  · rintro ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩
    have hne : (⟨a, ha⟩ : Fin n) ≠ ⟨b, hb⟩ := fun h ↦ by have : a = b := congrArg Fin.val h; omega
    exact ⟨⟨s(⟨a, ha⟩, ⟨b, hb⟩), hne⟩, hC ⟨a, ha⟩ ⟨b, hb⟩ hne hab⟩

private lemma two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  rw [Nat.choose_two_right]; rcases Nat.even_mul_pred_self k with ⟨q, hq⟩; omega

private lemma two_mul_choose_two_succ (k : ℕ) : 2 * (k + 1).choose 2 = (k + 1) * k := by
  simpa using two_mul_choose_two (k + 1)

private lemma mul_add_inj {n a₁ b₁ a₂ b₂ : ℕ} (hb1 : b₁ < n) (hb2 : b₂ < n)
    (h : a₁ * n + b₁ = a₂ * n + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : a₁ = a₂ := by
    rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
    · have : a₁ + 1 ≤ a₂ := hlt; nlinarith
    · rfl
    · have : a₂ + 1 ≤ a₁ := hgt; nlinarith
  subst ha
  exact ⟨rfl, by omega⟩

end PairCounting

section GallaiTn

/-- The Gallai edge coloring `Tₙ` on `⊤ : SimpleGraph (Fin n)`, assigning `min i.1 j.1` to each
edge `s(i, j)`. -/
def gallaiTn (n : ℕ) : (⊤ : SimpleGraph (Fin n)).EdgeLabeling ℕ :=
  EdgeLabeling.mk (fun i j _ ↦ min i.1 j.1) (fun i j _ ↦ min_comm j.1 i.1)

/-- Definitional expansion of `gallaiTn`. -/
lemma gallaiTn_def (n : ℕ) :
    gallaiTn n = EdgeLabeling.mk (fun i j _ ↦ min i.1 j.1) (fun i j _ ↦ min_comm j.1 i.1) := rfl

/-- Color of edge `s(i, j)` in `gallaiTn n`. -/
@[simp, grind =]
lemma gallaiTn_get {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    (gallaiTn n).get i j h = min i.1 j.1 := rfl

private lemma no_rainbow_of_min_coloring {n k : ℕ}
    {C : (⊤ : SimpleGraph (Fin n)).EdgeLabeling ℕ} {x y z : Fin n}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hx : x.1 < k) (hy : y.1 < k) (hz : z.1 < k)
    (hC : ∀ (a b : Fin n) (h : a ≠ b), a.1 < k → b.1 < k → C.get a b h = min a.1 b.1)
    (hc₁ : C.get x y hxy ≠ C.get x z hxz) (hc₂ : C.get x y hxy ≠ C.get y z hyz)
    (hc₃ : C.get x z hxz ≠ C.get y z hyz) : False := by
  rw [hC x y hxy hx hy, hC x z hxz hx hz] at hc₁
  rw [hC x y hxy hx hy, hC y z hyz hy hz] at hc₂
  rw [hC x z hxz hx hz, hC y z hyz hy hz] at hc₃
  have h1 := Fin.val_ne_of_ne hxy; have h2 := Fin.val_ne_of_ne hxz
  have h3 := Fin.val_ne_of_ne hyz; omega

/-- `gallaiTn n` contains no proper `1K₃` (no rainbow triangle). -/
theorem not_hasProperMK3_one_gallaiTn (n : ℕ) : ¬ HasProperMK3 (gallaiTn n) 1 := by
  rw [hasProperMK3_iff_triangles]; rintro ⟨u, v, w, htri, -⟩
  obtain ⟨huv, huw, hvw, hc₁, hc₂, hc₃⟩ := htri 0
  exact no_rainbow_of_min_coloring huv huw hvw (u 0).2 (v 0).2 (w 0).2
    (fun a b h _ _ ↦ gallaiTn_get a b h) hc₁ hc₂ hc₃

/-- `gallaiTn n` contains no rainbow `3`-clique. -/
theorem not_hasRainbowClique_three_gallaiTn (n : ℕ) : ¬ (gallaiTn n).HasRainbowClique 3 := by
  rw [← hasProperMK3_one_iff]; exact not_hasProperMK3_one_gallaiTn n

/-- The exact color finset of `gallaiTn n` is `Finset.range (n - 1)`. -/
lemma colorFinset_gallaiTn (n : ℕ) : (gallaiTn n).colorFinset = Finset.range (n - 1) := by
  rw [colorFinset_eq_image_topPairs (fun a _ ↦ a) (fun i j h hij ↦ by
    rw [gallaiTn_get, min_eq_left (Fin.val_le_of_le hij.le)])]
  exact image_topPairs_fst n

/-- `gallaiTn n` uses `n - 1` distinct colors (and `0` colors when `n = 0`). -/
theorem card_colorFinset_gallaiTn (n : ℕ) : #(gallaiTn n).colorFinset = n - 1 := by
  rw [colorFinset_gallaiTn, Finset.card_range]

/-- At `n = 0`, `gallaiTn 0` uses `0` colors. -/
lemma card_colorFinset_gallaiTn_zero : #(gallaiTn 0).colorFinset = 0 := card_colorFinset_gallaiTn 0

/-- Edge-plus-color sum of `gallaiTn n`: `e(Tₙ) + c(Tₙ) = n.choose 2 + n - 1` for `n ≥ 1`. -/
theorem card_edgeFinset_add_card_colorFinset_gallaiTn {n : ℕ} (hn : 1 ≤ n) :
    #(⊤ : SimpleGraph (Fin n)).edgeFinset + #(gallaiTn n).colorFinset = n.choose 2 + n - 1 := by
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin,
    card_colorFinset_gallaiTn]; omega

end GallaiTn

section LiLiConjecture

/-- **L. Li–X. Li conjecture**: for all `m ≥ 1` and graphs `G` on `n ≥ 5m` vertices,
`e(G) + c(G) ≥ (n + 1).choose 2 + 6m - 6` implies that `G` admits a proper `mK₃`. Disproved in
`not_liLiConjecture`. -/
def liLiConjecture : Prop :=
  ∀ {m : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {K : Type} [DecidableEq K] (C : G.EdgeLabeling K),
    1 ≤ m → 5 * m ≤ Fintype.card V →
    (Fintype.card V + 1).choose 2 + 6 * m - 6 ≤ #G.edgeFinset + #C.colorFinset →
    HasProperMK3 C m

/-- Definitional expansion of `liLiConjecture`. -/
lemma liLiConjecture_def :
    liLiConjecture =
      (∀ {m : ℕ} {V : Type} [Fintype V] [DecidableEq V]
        {G : SimpleGraph V} [DecidableRel G.Adj] {K : Type} [DecidableEq K]
        (C : G.EdgeLabeling K), 1 ≤ m → 5 * m ≤ Fintype.card V →
        (Fintype.card V + 1).choose 2 + 6 * m - 6 ≤ #G.edgeFinset + #C.colorFinset →
        HasProperMK3 C m) := rfl

private lemma card_edgeFinset_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype G.edgeSet] [Fintype H.edgeSet] (e : G ≃g H) : #G.edgeFinset = #H.edgeFinset := by
  rw [SimpleGraph.edgeFinset_card, SimpleGraph.edgeFinset_card]
  exact Fintype.card_congr e.mapEdgeSet

private lemma card_colorFinset_iso {V W K : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype G.edgeSet] [Fintype H.edgeSet] [DecidableEq K] (C : H.EdgeLabeling K) (e : G ≃g H) :
    #(C.pullback e.toHom).colorFinset = #C.colorFinset := by
  congr 1; ext r
  simp only [EdgeLabeling.mem_colorFinset_iff, EdgeLabeling.mem_colorSet_iff,
    EdgeLabeling.pullback_apply]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨e.toHom.mapEdgeSet x, hx⟩,
    fun ⟨y, hy⟩ ↦ ⟨e.symm.mapEdgeSet y, (congrArg C (e.mapEdgeSet.apply_symm_apply y)).trans hy⟩⟩

/-- Equivalence between `liLiConjecture` and its specialization to `Fin n` and `ℕ` colorings. -/
theorem liLiConjecture_iff_fin :
    liLiConjecture ↔
      ∀ {m n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (C : G.EdgeLabeling ℕ),
        1 ≤ m → 5 * m ≤ n → (n + 1).choose 2 + 6 * m - 6 ≤ #G.edgeFinset + #C.colorFinset →
        HasProperMK3 C m := by
  constructor
  · intro h m n G _ C hm hn hbound; exact h C hm (by simpa using hn) (by simpa using hbound)
  · intro h m V _ _ G _ K _ C hm hn hbound
    let n := Fintype.card V; let eqv := (Fintype.equivFin V).symm
    let G' := G.comap eqv; let e := SimpleGraph.Iso.comap eqv G; let C' := C.pullback e.toHom
    obtain ⟨g, -, hcard_g, _⟩ := C'.exists_compRight_nat
    have hbound' : (n + 1).choose 2 + 6 * m - 6 ≤
        #G'.edgeFinset + #(C'.compRight g).colorFinset := by
      rw [card_edgeFinset_iso e, hcard_g, card_colorFinset_iso C e]; exact hbound
    obtain ⟨f, hclq, hrb, hdisj⟩ := h (C'.compRight g) hm hn hbound'
    have hmk3 : HasProperMK3 C' m :=
      ⟨f, hclq, fun i e₁ e₂ heq ↦ hrb i (congrArg g heq), hdisj⟩
    exact hmk3.pullback_of_injective e.injective

/-- Block level of vertex `x` in `liLiConstruction n m`: `0` for `T_{n - 5m + 5}`, and `1 + i`
for the `(i + 1)`-th rainbow `K₅` block. -/
def liLiLevel (n m x : ℕ) : ℕ :=
  let base := n - 5 * (m - 1)
  if x < base then 0 else 1 + (x - base) / 5

/-- Edge color between vertices `x` and `y` in `liLiConstruction n m`. -/
def liLiColor (n m x y : ℕ) : ℕ :=
  let base := n - 5 * (m - 1)
  let u := min x y; let v := max x y
  let lu := liLiLevel n m u; let lv := liLiLevel n m v
  if lu ≠ lv then base + (max lu lv - 1)
  else if lv = 0 then u
  else base + (m - 1) + 25 * (lv - 1) + 5 * ((u - base) % 5) + ((v - base) % 5)

/-- L. Li and X. Li's proper-`mK₃`-free edge coloring of `Kₙ`: `T_{n - 5m + 5}` joined
iteratively with `m - 1` disjoint rainbow `K₅` blocks, where edges from each new `K₅` to
earlier vertices share one fresh color. -/
def liLiConstruction (n m : ℕ) : (⊤ : SimpleGraph (Fin n)).EdgeLabeling ℕ :=
  EdgeLabeling.mk (fun i j _ ↦ liLiColor n m i.1 j.1)
    (fun i j _ ↦ by simp only [liLiColor, min_comm j.1 i.1, max_comm j.1 i.1])

/-- Definitional expansion of `liLiConstruction`. -/
lemma liLiConstruction_def (n m : ℕ) :
    liLiConstruction n m = EdgeLabeling.mk (fun i j _ ↦ liLiColor n m i.1 j.1)
      (fun i j _ ↦ by simp only [liLiColor, min_comm j.1 i.1, max_comm j.1 i.1]) := rfl

/-- Color of edge `s(i, j)` in `liLiConstruction n m`. -/
@[simp, grind =]
lemma liLiConstruction_get {n m : ℕ} (i j : Fin n) (h : i ≠ j) :
    (liLiConstruction n m).get i j h = liLiColor n m i.1 j.1 := rfl

private lemma liLiLevel_of_lt {n m x : ℕ} (h : x < n - 5 * (m - 1)) : liLiLevel n m x = 0 := by
  dsimp only [liLiLevel]
  split_ifs
  rfl

private lemma liLiLevel_of_ge {n m x : ℕ} (h : n - 5 * (m - 1) ≤ x) :
    liLiLevel n m x = 1 + (x - (n - 5 * (m - 1))) / 5 := by
  dsimp only [liLiLevel]
  rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' (Nat.not_lt.mpr h)]

private lemma liLiLevel_eq_zero_iff {n m x : ℕ} :
    liLiLevel n m x = 0 ↔ x < n - 5 * (m - 1) := by dsimp only [liLiLevel]; split_ifs <;> omega

private lemma liLiLevel_block {n m i u : ℕ} (hu : u < 5) :
    liLiLevel n m (n - 5 * (m - 1) + 5 * i + u) = 1 + i := by
  rw [liLiLevel_of_ge (by omega),
    show n - 5 * (m - 1) + 5 * i + u - (n - 5 * (m - 1)) = u + 5 * i by omega,
    Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hu]
  omega

private lemma liLiLevel_mono {n m x y : ℕ} (hxy : x ≤ y) :
    liLiLevel n m x ≤ liLiLevel n m y := by
  dsimp only [liLiLevel]
  split_ifs with hx hy
  · exact le_rfl
  · omega
  · omega
  · exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.sub_le_sub_right hxy _)) 1

/-- When `m = 1`, `liLiConstruction n 1` coincides with `gallaiTn n`. -/
lemma liLiConstruction_one (n : ℕ) : liLiConstruction n 1 = gallaiTn n := by
  ext i j h
  have hi : i.1 < n - 5 * (1 - 1) := by have := i.2; omega
  have hj : j.1 < n - 5 * (1 - 1) := by have := j.2; omega
  simp only [liLiConstruction_get, gallaiTn_get, liLiColor,
    liLiLevel_of_lt (show min i.1 j.1 < n - 5 * (1 - 1) by omega),
    liLiLevel_of_lt (show max i.1 j.1 < n - 5 * (1 - 1) by omega),
    ne_self_iff_false, ↓reduceIte]

/-- Number of colors used by `liLiConstruction n m` when `1 ≤ m` and `5m - 4 ≤ n`. -/
theorem card_colorFinset_liLiConstruction {n m : ℕ} (hm : 1 ≤ m) (hn : 5 * m - 4 ≤ n) :
    #(liLiConstruction n m).colorFinset = n + 6 * m - 7 := by
  let base := n - 5 * (m - 1)
  have hbase_pos : 1 ≤ base := by omega
  have himg : (liLiConstruction n m).colorFinset =
      (topPairs n).image fun p ↦ liLiColor n m p.1 p.2 :=
    colorFinset_eq_image_topPairs (liLiColor n m) fun _ _ _ _ ↦ rfl
  let P₀ := (topPairs n).filter fun p ↦ p.2 < base
  let Pc := (topPairs n).filter fun p ↦ base ≤ p.2 ∧ liLiLevel n m p.1 ≠ liLiLevel n m p.2
  let Pb := (topPairs n).filter fun p ↦ base ≤ p.2 ∧ liLiLevel n m p.1 = liLiLevel n m p.2
  have hP_part : topPairs n = P₀ ∪ (Pc ∪ Pb) := by
    ext p; simp only [P₀, Pc, Pb, Finset.mem_union, Finset.mem_filter]; grind
  let f := fun p : ℕ × ℕ ↦ liLiColor n m p.1 p.2
  have hP0_img : P₀.image f = Finset.range (base - 1) :=
    image_filter_lt_eq_range (Nat.sub_le _ _) (liLiColor n m) fun a b hab hb ↦ by
      dsimp only [liLiColor]
      rw [min_eq_left hab.le, max_eq_right hab.le, liLiLevel_of_lt (hab.trans hb),
        liLiLevel_of_lt hb]
      simp
  have hPc_img : Pc.image f = (Finset.range (m - 1)).image (base + ·) := by
    ext r; simp only [Pc, f, Finset.mem_image, Finset.mem_filter, mem_topPairs, Prod.exists,
      Finset.mem_range]
    constructor
    · rintro ⟨a, b, ⟨⟨ha, hb, hab⟩, hba, hne⟩, rfl⟩
      have hle := liLiLevel_mono hab.le (n := n) (m := m)
      refine ⟨liLiLevel n m b - 1, ?_, ?_⟩
      · rw [liLiLevel_of_ge hba]
        exact Nat.add_sub_cancel_left 1 _ ▸ (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)
      · dsimp only [liLiColor]
        rw [min_eq_left hab.le, max_eq_right hab.le, ite_eq_left_iff.mpr (fun h ↦ absurd hne h),
          max_eq_right hle]
    · rintro ⟨i, hi, rfl⟩
      have h02 : 0 < base + 5 * i := by omega
      have hl0 : liLiLevel n m 0 = 0 := liLiLevel_of_lt hbase_pos
      have hl2 : liLiLevel n m (base + 5 * i) = 1 + i := by
        simpa using liLiLevel_block (n := n) (m := m) (i := i) (u := 0) (by decide)
      refine ⟨0, base + 5 * i, ⟨⟨by omega, by omega, h02⟩, by omega, by omega⟩, ?_⟩
      dsimp only [liLiColor]
      rw [min_eq_left h02.le, max_eq_right h02.le, hl0, hl2,
        ite_eq_left_iff.mpr (fun h ↦ absurd h (by omega))]
      simp only [Nat.zero_le, sup_of_le_right, Nat.add_sub_cancel_left]
      rfl
  have hPb_img_card : #(Pb.image f) = 10 * (m - 1) := by
    let Q := Finset.range (m - 1) ×ˢ topPairs 5
    let g : ℕ × ℕ × ℕ → ℕ := fun x ↦ base + (m - 1) + 25 * x.1 + 5 * x.2.1 + x.2.2
    have hQ_card : #Q = 10 * (m - 1) := by
      rw [Finset.card_product, Finset.card_range, card_topPairs]
      have h5 : Nat.choose 5 2 = 10 := by decide
      rw [h5, mul_comm]
    have hPb_img : Pb.image f = Q.image g := by
      ext r; simp only [Pb, Q, f, g, Finset.mem_image, Finset.mem_filter, mem_topPairs,
        Finset.mem_product, Finset.mem_range, Prod.exists]
      constructor
      · rintro ⟨a, b, ⟨⟨ha, hb, hab⟩, hba, heq⟩, rfl⟩
        have hpos : 0 < liLiLevel n m b := by rw [liLiLevel_of_ge hba]; omega
        have haa : base ≤ a := Nat.le_of_not_lt fun h ↦ by
          have := liLiLevel_of_lt (n := n) (m := m) h; omega
        have hdiv : (a - base) / 5 = (b - base) / 5 := by
          rw [liLiLevel_of_ge haa, liLiLevel_of_ge hba] at heq; omega
        have hl : liLiLevel n m b - 1 = (a - base) / 5 := by rw [liLiLevel_of_ge hba]; omega
        have ha_eq := Nat.div_add_mod (a - base) 5; have hb_eq := Nat.div_add_mod (b - base) 5
        refine ⟨(a - base) / 5, (a - base) % 5, (b - base) % 5,
          ⟨(Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega), Nat.mod_lt _ (by decide),
            Nat.mod_lt _ (by decide), by omega⟩, ?_⟩
        dsimp only [liLiColor]
        rw [min_eq_left hab.le, max_eq_right hab.le, ite_eq_right_iff.mpr (fun h ↦ absurd heq h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), hl]
      · rintro ⟨i, u, v, ⟨hi, hu, hv, huv⟩, rfl⟩
        have hla := liLiLevel_block (n := n) (m := m) (i := i) hu
        have hlb := liLiLevel_block (n := n) (m := m) (i := i) hv
        refine ⟨base + 5 * i + u, base + 5 * i + v,
          ⟨⟨by omega, by omega, by omega⟩, by omega, hla.trans hlb.symm⟩, ?_⟩
        dsimp only [liLiColor]
        rw [min_eq_left (by omega : base + 5 * i + u ≤ base + 5 * i + v),
          max_eq_right (by omega : base + 5 * i + u ≤ base + 5 * i + v), hla, hlb,
          ite_eq_right_iff.mpr (fun h ↦ absurd rfl h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
          show base + 5 * i + u - base = u + 5 * i by omega,
          show base + 5 * i + v - base = v + 5 * i by omega,
          Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv]
        omega
    have hg_inj : Set.InjOn g (Q : Set (ℕ × ℕ × ℕ)) := by
      rintro ⟨i₁, u₁, v₁⟩ h1 ⟨i₂, u₂, v₂⟩ h2 h
      simp only [Q, Finset.mem_coe, Finset.mem_product, Finset.mem_range, mem_topPairs] at h1 h2
      dsimp only [g] at h; have : i₁ = i₂ := by omega
      have : u₁ = u₂ := by omega
      have : v₁ = v₂ := by omega
      simp_all
    rw [hPb_img, Finset.card_image_of_injOn hg_inj, hQ_card]
  have hdisj1 : Disjoint (P₀.image f) (Pc.image f ∪ Pb.image f) := by
    rw [Finset.disjoint_left, hP0_img]; intro r hr h2; rw [Finset.mem_range] at hr
    rcases Finset.mem_union.mp h2 with hc | hb
    · rw [hPc_img, Finset.mem_image] at hc; obtain ⟨i, _, rfl⟩ := hc; omega
    · rw [Finset.mem_image] at hb; obtain ⟨⟨a, b⟩, hpb, rfl⟩ := hb
      simp only [Pb, Finset.mem_filter, mem_topPairs] at hpb
      have hpos : 0 < liLiLevel n m b := by rw [liLiLevel_of_ge hpb.2.1]; omega
      dsimp only [f, liLiColor] at hr
      rw [min_eq_left hpb.1.2.2.le, max_eq_right hpb.1.2.2.le] at hr
      split_ifs at hr <;> omega
  have hdisj2 : Disjoint (Pc.image f) (Pb.image f) := by
    rw [Finset.disjoint_left, hPc_img]; intro r hr hb; rw [Finset.mem_image] at hr hb
    obtain ⟨i, hi, rfl⟩ := hr; obtain ⟨⟨a, b⟩, hpb, hfab⟩ := hb
    simp only [Pb, Finset.mem_filter, mem_topPairs] at hpb
    have hpos : 0 < liLiLevel n m b := by rw [liLiLevel_of_ge hpb.2.1]; omega
    dsimp only [f, liLiColor] at hfab
    rw [min_eq_left hpb.1.2.2.le, max_eq_right hpb.1.2.2.le] at hfab
    rw [Finset.mem_range] at hi; split_ifs at hfab <;> omega
  rw [himg, hP_part, Finset.image_union, Finset.image_union,
    Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
    hP0_img, Finset.card_range, hPc_img, Finset.card_image_of_injective _ (fun _ _ h ↦ by omega),
    Finset.card_range, hPb_img_card]
  omega

/-- Edge-plus-color sum of `liLiConstruction n m`:
`e(G) + c(G) = n.choose 2 + n + 6m - 7` for `m ≥ 1` and `n ≥ 5m`. -/
theorem card_edgeFinset_add_card_colorFinset_liLiConstruction {n m : ℕ} (hm : 1 ≤ m)
    (hn : 5 * m ≤ n) :
    #(⊤ : SimpleGraph (Fin n)).edgeFinset + #(liLiConstruction n m).colorFinset =
      n.choose 2 + n + 6 * m - 7 := by
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin,
    card_colorFinset_liLiConstruction hm (by omega)]; omega

private lemma liLi_rainbow_same_block {n m : ℕ} {x y z : Fin n}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hc₁ : (liLiConstruction n m).get x y hxy ≠ (liLiConstruction n m).get x z hxz)
    (hc₂ : (liLiConstruction n m).get x y hxy ≠ (liLiConstruction n m).get y z hyz)
    (hc₃ : (liLiConstruction n m).get x z hxz ≠ (liLiConstruction n m).get y z hyz) :
    liLiLevel n m x.1 = liLiLevel n m y.1 ∧
      liLiLevel n m y.1 = liLiLevel n m z.1 ∧ 0 < liLiLevel n m x.1 := by
  let base := n - 5 * (m - 1)
  let lx := liLiLevel n m x.1; let ly := liLiLevel n m y.1; let lz := liLiLevel n m z.1
  have hne_eq : ∀ (a b c d : Fin n) (hab : a ≠ b) (hcd : c ≠ d),
      liLiLevel n m a.1 ≠ liLiLevel n m b.1 → liLiLevel n m c.1 ≠ liLiLevel n m d.1 →
      max (liLiLevel n m a.1) (liLiLevel n m b.1) =
        max (liLiLevel n m c.1) (liLiLevel n m d.1) →
      (liLiConstruction n m).get a b hab = (liLiConstruction n m).get c d hcd := by
    intro a b c d hab hcd h1 h2 hmax
    have hcol : ∀ {p q : Fin n} (hpq : p ≠ q), liLiLevel n m p.1 ≠ liLiLevel n m q.1 →
        (liLiConstruction n m).get p q hpq =
          base + (max (liLiLevel n m p.1) (liLiLevel n m q.1) - 1) := by
      intro p q hpq hne; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hpq) with hlt | hgt
      · dsimp only [liLiConstruction_get, liLiColor]
        rw [min_eq_left hlt.le, max_eq_right hlt.le, ite_eq_left_iff.mpr fun h ↦ absurd hne h]
      · dsimp only [liLiConstruction_get, liLiColor]
        rw [min_eq_right hgt.le, max_eq_left hgt.le,
          ite_eq_left_iff.mpr fun h ↦ absurd hne.symm h, max_comm]
    rw [hcol hab h1, hcol hcd h2, hmax]
  have heq : lx = ly ∧ ly = lz := by
    rcases lt_trichotomy lx ly with hxy_lt | hxy_eq | hyx_lt
    · rcases lt_trichotomy ly lz with hyz_lt | hyz_eq | hzy_lt
      · exact absurd (hne_eq x z y z hxz hyz (hxy_lt.trans hyz_lt).ne hyz_lt.ne (by omega)) hc₃
      · exact absurd (hne_eq x y x z hxy hxz hxy_lt.ne (hyz_eq ▸ hxy_lt).ne (by omega)) hc₁
      · exact absurd (hne_eq x y y z hxy hyz hxy_lt.ne hzy_lt.ne.symm (by omega)) hc₂
    · rcases lt_trichotomy ly lz with hyz_lt | hyz_eq | hzy_lt
      · exact absurd (hne_eq x z y z hxz hyz (hxy_eq ▸ hyz_lt).ne hyz_lt.ne (by omega)) hc₃
      · exact ⟨hxy_eq, hyz_eq⟩
      · exact absurd
          (hne_eq x z y z hxz hyz (hxy_eq ▸ hzy_lt).ne.symm hzy_lt.ne.symm (by omega)) hc₃
    · rcases lt_trichotomy lx lz with hxz_lt | hxz_eq | hzx_lt
      · exact absurd (hne_eq x z y z hxz hyz hxz_lt.ne (hyx_lt.trans hxz_lt).ne (by omega)) hc₃
      · exact absurd (hne_eq x y y z hxy hyz hyx_lt.ne.symm (hxz_eq ▸ hyx_lt).ne (by omega)) hc₂
      · exact absurd (hne_eq x y x z hxy hxz hyx_lt.ne.symm hzx_lt.ne.symm (by omega)) hc₁
  have hpos : 0 < lx := by
    by_contra hx0; have hlx0 : lx = 0 := by omega
    refine no_rainbow_of_min_coloring (n := n) (k := base) hxy hxz hyz
      (liLiLevel_eq_zero_iff.mp hlx0) (liLiLevel_eq_zero_iff.mp (heq.1.symm.trans hlx0))
      (liLiLevel_eq_zero_iff.mp ((heq.1.trans heq.2).symm.trans hlx0)) (fun a b hab ha hb ↦ ?_)
      hc₁ hc₂ hc₃
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · dsimp only [liLiConstruction_get, liLiColor]
      rw [min_eq_left hlt.le, max_eq_right hlt.le, liLiLevel_of_lt ha, liLiLevel_of_lt hb]
      simp
    · dsimp only [liLiConstruction_get, liLiColor]
      rw [min_eq_right hgt.le, max_eq_left hgt.le, liLiLevel_of_lt ha, liLiLevel_of_lt hb]
      simp
  exact ⟨heq.1, heq.2, hpos⟩

/-- `liLiConstruction n m` admits no proper `mK₃` for any `m ≥ 1`. -/
theorem not_hasProperMK3_liLiConstruction {n m : ℕ} (hm : 1 ≤ m) :
    ¬ HasProperMK3 (liLiConstruction n m) m := by
  rw [hasProperMK3_iff_triangles]; rintro ⟨u, v, w, htri, hdisj⟩
  let base := n - 5 * (m - 1)
  have htri_prop : ∀ i : Fin m, (u i ≠ v i ∧ u i ≠ w i ∧ v i ≠ w i) ∧
      liLiLevel n m (u i).1 = liLiLevel n m (v i).1 ∧
      liLiLevel n m (v i).1 = liLiLevel n m (w i).1 ∧
      0 < liLiLevel n m (u i).1 ∧ liLiLevel n m (u i).1 - 1 < m - 1 := by
    intro i; obtain ⟨huv, huw, hvw, hc₁, hc₂, hc₃⟩ := htri i
    obtain ⟨h1, h2, hpos⟩ := liLi_rainbow_same_block huv huw hvw hc₁ hc₂ hc₃
    have hu_lt := (u i).2
    have hge : base ≤ (u i).1 := Nat.le_of_not_lt fun h ↦ by
      have := liLiLevel_of_lt (n := n) (m := m) h; omega
    have hlt_blk : liLiLevel n m (u i).1 - 1 < m - 1 := by
      rw [liLiLevel_of_ge hge]
      exact Nat.add_sub_cancel_left 1 _ ▸ (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)
    exact ⟨⟨huv, huw, hvw⟩, h1, h2, hpos, hlt_blk⟩
  let blk : Fin m → Fin (m - 1) := fun i ↦ ⟨liLiLevel n m (u i).1 - 1, (htri_prop i).2.2.2.2⟩
  obtain ⟨i, j, hij, hblk⟩ := Fintype.exists_ne_map_eq_of_card_lt blk
    (by simp only [Fintype.card_fin]; omega)
  have hlev_eq : liLiLevel n m (u i).1 = liLiLevel n m (u j).1 := by
    have h := congrArg Fin.val hblk; have hpi := (htri_prop i).2.2.2.1
    have hpj := (htri_prop j).2.2.2.1; dsimp only [blk] at h; omega
  let triVert : Fin m → Fin 3 → Fin n | k, 0 => u k | k, 1 => v k | k, 2 => w k
  have htri_inj : ∀ k, Function.Injective (triVert k) := by
    intro k a b hab; obtain ⟨huv, huw, hvw⟩ := (htri_prop k).1
    fin_cases a <;> fin_cases b <;> dsimp only [triVert] at hab
    all_goals first | rfl | exact absurd hab huv | exact absurd hab huv.symm |
      exact absurd hab huw | exact absurd hab huw.symm | exact absurd hab hvw |
      exact absurd hab hvw.symm
  have htri_mem : ∀ k a, triVert k a ∈ ({u k, v k, w k} : Set (Fin n)) := by
    intro k a; fin_cases a <;> simp [triVert]
  let verts : Fin 2 × Fin 3 → Fin n | (0, a) => triVert i a | (1, a) => triVert j a
  have hverts_inj : Function.Injective verts := by
    rintro ⟨s₁, a₁⟩ ⟨s₂, a₂⟩ hab; fin_cases s₁ <;> fin_cases s₂ <;> dsimp only [verts] at hab
    · exact congrArg (0, ·) (htri_inj i hab)
    · exact absurd (hab ▸ htri_mem i a₁) (Set.disjoint_left.mp (hdisj hij) · (htri_mem j a₂))
    · exact absurd (hab.symm ▸ htri_mem j a₁) (Set.disjoint_left.mp (hdisj hij) (htri_mem i a₂) ·)
    · exact congrArg (1, ·) (htri_inj j hab)
  have hverts_lvl : ∀ p : Fin 2 × Fin 3, liLiLevel n m (verts p).1 = liLiLevel n m (u i).1 := by
    rintro ⟨s, a⟩; have hi := (htri_prop i).2; have hj := (htri_prop j).2
    fin_cases s <;> fin_cases a <;>
      first | rfl | exact hi.1.symm | exact (hi.1.trans hi.2.1).symm | exact hlev_eq.symm |
        exact (hlev_eq.trans hj.1).symm | exact (hlev_eq.trans (hj.1.trans hj.2.1)).symm
  let off : Fin 2 × Fin 3 → Fin 5 :=
    fun p ↦ ⟨((verts p).1 - base) % 5, Nat.mod_lt _ (by decide)⟩
  have hoff_inj : Function.Injective off := by
    intro a b hab; apply hverts_inj; apply Fin.ext
    have ha_lvl := hverts_lvl a; have hb_lvl := hverts_lvl b
    have hpos := (htri_prop i).2.2.2.1
    have ha_ge : base ≤ (verts a).1 := Nat.le_of_not_lt fun h ↦ by
      have := liLiLevel_of_lt (n := n) (m := m) h; omega
    have hb_ge : base ≤ (verts b).1 := Nat.le_of_not_lt fun h ↦ by
      have := liLiLevel_of_lt (n := n) (m := m) h; omega
    rw [liLiLevel_of_ge ha_ge] at ha_lvl; rw [liLiLevel_of_ge hb_ge] at hb_lvl
    have hmod : ((verts a).1 - base) % 5 = ((verts b).1 - base) % 5 := congrArg Fin.val hab
    have hda := Nat.div_add_mod ((verts a).1 - base) 5
    have hdb := Nat.div_add_mod ((verts b).1 - base) 5
    omega
  have hcard := Fintype.card_le_of_injective off hoff_inj
  simp at hcard

end LiLiConjecture

section SharpMK3Construction

/-- Edge color between vertices `x` and `y` in Construction `con: m>1` (`sharpMK3Construction`). -/
def sharpMK3Color (n m x y : ℕ) : ℕ :=
  let k := n - (m - 1)
  let a := min x y; let b := max x y
  if b < k then a else n + a * n + b

/-- Construction `con: m>1`: complete graph on `Fin n` embedding `T_{n - m + 1}` on the first
`n - (m - 1)` vertices and coloring every remaining edge with a distinct color `n + a * n + b`.
Matches `gallaiTn n` at `m = 1`. -/
def sharpMK3Construction (n m : ℕ) : (⊤ : SimpleGraph (Fin n)).EdgeLabeling ℕ :=
  EdgeLabeling.mk (fun i j _ ↦ sharpMK3Color n m i.1 j.1)
    (fun i j _ ↦ by simp only [sharpMK3Color, min_comm j.1 i.1, max_comm j.1 i.1])

/-- Definitional expansion of `sharpMK3Construction`. -/
lemma sharpMK3Construction_def (n m : ℕ) :
    sharpMK3Construction n m = EdgeLabeling.mk (fun i j _ ↦ sharpMK3Color n m i.1 j.1)
      (fun i j _ ↦ by simp only [sharpMK3Color, min_comm j.1 i.1, max_comm j.1 i.1]) := rfl

/-- Color of edge `s(i, j)` in `sharpMK3Construction n m`. -/
@[simp, grind =]
lemma sharpMK3Construction_get {n m : ℕ} (i j : Fin n) (h : i ≠ j) :
    (sharpMK3Construction n m).get i j h = sharpMK3Color n m i.1 j.1 := rfl

/-- When `m = 1`, `sharpMK3Construction n 1` coincides with `gallaiTn n`. -/
lemma sharpMK3Construction_one (n : ℕ) : sharpMK3Construction n 1 = gallaiTn n := by
  ext i j h; have hi : i.1 < n - (1 - 1) := by have := i.2; omega
  have hj : j.1 < n - (1 - 1) := by have := j.2; omega
  dsimp only [sharpMK3Construction_get, gallaiTn_get, sharpMK3Color]
  rw [ite_eq_left_iff.mpr fun hn ↦ absurd (max_lt_iff.mpr ⟨hi, hj⟩) hn]

/-- `sharpMK3Construction n m` uses `m * n - (m + 1).choose 2` colors for `1 ≤ m ≤ n`. -/
theorem card_colorFinset_sharpMK3Construction {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    #(sharpMK3Construction n m).colorFinset = m * n - (m + 1).choose 2 := by
  let k := n - (m - 1); have hk_le : k ≤ n := Nat.sub_le _ _; have hk_pos : 1 ≤ k := by omega
  have himg : (sharpMK3Construction n m).colorFinset =
      (topPairs n).image fun p ↦ sharpMK3Color n m p.1 p.2 :=
    colorFinset_eq_image_topPairs (sharpMK3Color n m) fun _ _ _ _ ↦ rfl
  let Pin := (topPairs n).filter fun p ↦ p.2 < k
  let Pout := (topPairs n).filter fun p ↦ k ≤ p.2
  have hP_part : topPairs n = Pin ∪ Pout := by
    ext p; simp only [Pin, Pout, Finset.mem_union, Finset.mem_filter]; grind
  have hP_disj : Disjoint Pin Pout := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Pin, Pout, Finset.mem_filter] at h1 h2; omega
  have hPin_eq : Pin = topPairs k := by
    ext ⟨a, b⟩; simp only [Pin, Finset.mem_filter, mem_topPairs]; omega
  let f := fun p : ℕ × ℕ ↦ sharpMK3Color n m p.1 p.2
  have hPin_img : Pin.image f = Finset.range (k - 1) :=
    image_filter_lt_eq_range hk_le (sharpMK3Color n m) fun a b hab hb ↦ by
      dsimp only [sharpMK3Color]
      rw [min_eq_left hab.le, max_eq_right hab.le, ite_eq_left_iff.mpr fun h ↦ absurd hb h]
  have hf_out_inj : Set.InjOn f (Pout : Set (ℕ × ℕ)) := by
    rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 h
    simp only [Pout, Finset.mem_coe, Finset.mem_filter, mem_topPairs] at h1 h2
    obtain ⟨⟨_, hb1, hab1⟩, hk1⟩ := h1; obtain ⟨⟨_, hb2, hab2⟩, hk2⟩ := h2
    dsimp only [f, sharpMK3Color] at h
    rw [min_eq_left hab1.le, max_eq_right hab1.le, min_eq_left hab2.le,
      max_eq_right hab2.le] at h
    split_ifs at h <;> try omega
    obtain ⟨ha, hb⟩ := mul_add_inj hb1 hb2 (by omega : a₁ * n + b₁ = a₂ * n + b₂)
    ext <;> assumption
  have hdisj_img : Disjoint (Pin.image f) (Pout.image f) := by
    rw [Finset.disjoint_left, hPin_img]
    intro r hr h2; rw [Finset.mem_range] at hr; rw [Finset.mem_image] at h2
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := h2; simp only [Pout, Finset.mem_filter, mem_topPairs] at hp
    dsimp only [f, sharpMK3Color] at hr
    rw [min_eq_left hp.1.2.2.le, max_eq_right hp.1.2.2.le] at hr
    split_ifs at hr <;> omega
  have hPout_card : #Pout = n.choose 2 - k.choose 2 := by
    have hsum := Finset.card_union_of_disjoint hP_disj
    rw [← hP_part, card_topPairs, hPin_eq, card_topPairs] at hsum; omega
  rw [himg, hP_part, Finset.image_union, Finset.card_union_of_disjoint hdisj_img,
    hPin_img, Finset.card_range, Finset.card_image_of_injOn hf_out_inj, hPout_card]
  have h2n := two_mul_choose_two n; have h2k := two_mul_choose_two k
  have h2m := two_mul_choose_two_succ m
  have hk_le_n : k.choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hk_le
  have h_le : (m + 1).choose 2 ≤ m * n := by nlinarith
  have hk_eq : k = n - m + 1 := by omega
  zify [hk_le_n, h_le, hm, hk_pos, show 1 ≤ n by omega] at h2n h2k h2m hm hmn ⊢
  have hkn : (k : ℤ) = (n : ℤ) - (m : ℤ) + 1 := by omega
  nlinarith

/-- Edge-plus-color sum of `sharpMK3Construction n m` for `1 ≤ m ≤ n`:
`e(G) + c(G) = n.choose 2 + m * n - (m + 1).choose 2`. -/
theorem card_edgeFinset_add_card_colorFinset_sharpMK3Construction {n m : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    #(⊤ : SimpleGraph (Fin n)).edgeFinset + #(sharpMK3Construction n m).colorFinset =
      n.choose 2 + m * n - (m + 1).choose 2 := by
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin,
    card_colorFinset_sharpMK3Construction hm hmn]
  have h2m := two_mul_choose_two_succ m; have h_le : (m + 1).choose 2 ≤ m * n := by nlinarith
  omega

/-- `sharpMK3Construction n m` admits no proper `mK₃` for any `m ≥ 1`. -/
theorem not_hasProperMK3_sharpMK3Construction {n m : ℕ} (hm : 1 ≤ m) :
    ¬ HasProperMK3 (sharpMK3Construction n m) m := by
  rw [hasProperMK3_iff_triangles]; rintro ⟨u, v, w, htri, hdisj⟩
  let k := n - (m - 1)
  have hhit : ∀ i : Fin m, k ≤ (u i).1 ∨ k ≤ (v i).1 ∨ k ≤ (w i).1 := by
    intro i; obtain ⟨huv, huw, hvw, hc₁, hc₂, hc₃⟩ := htri i
    by_contra hno; push Not at hno
    refine no_rainbow_of_min_coloring (n := n) (k := k) huv huw hvw hno.1 hno.2.1 hno.2.2
      (fun a b hab ha hb ↦ ?_) hc₁ hc₂ hc₃
    dsimp only [sharpMK3Construction_get, sharpMK3Color]
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd (max_lt_iff.mpr ⟨ha, hb⟩) hn]
  let pick : Fin m → Fin n := fun i ↦ if k ≤ (u i).1 then u i else if k ≤ (v i).1 then v i else w i
  have hpick_mem : ∀ i, pick i ∈ ({u i, v i, w i} : Set (Fin n)) := by
    intro i; dsimp only [pick]; split_ifs <;> simp
  have hpick_ge : ∀ i, k ≤ (pick i).1 := by
    intro i; dsimp only [pick]; rcases hhit i with h | h | h
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn]; exact h
    · split_ifs <;> assumption
    · split_ifs <;> assumption
  let slot : Fin m → Fin (m - 1) := fun i ↦
    ⟨(pick i).1 - k, by have h1 := hpick_ge i; have h2 := (pick i).2; omega⟩
  have hslot_inj : Function.Injective slot := by
    intro i j hij; by_contra hne
    have hpeq : pick i = pick j := Fin.ext (by
      have h1 := hpick_ge i; have h2 := hpick_ge j
      have h3 : (pick i).1 - k = (pick j).1 - k := congrArg Fin.val hij; omega)
    exact Set.disjoint_left.mp (hdisj hne) (hpick_mem i) (hpeq ▸ hpick_mem j)
  have hcard := Fintype.card_le_of_injective slot hslot_inj
  simp only [Fintype.card_fin] at hcard; omega

/-- Non-strict comparison with L. Li–X. Li's construction: holds for `m ≥ 2` and `14 + m ≤ 2n`.
-/
lemma sharpMK3_ge_liLi_of_le {n m : ℕ} (hm : 2 ≤ m) (hn : 14 + m ≤ 2 * n) :
    n.choose 2 + n + 6 * m - 7 ≤ n.choose 2 + m * n - (m + 1).choose 2 := by
  have h2m := two_mul_choose_two_succ m; have h_le : (m + 1).choose 2 ≤ m * n := by nlinarith
  have h_le2 : (m + 1).choose 2 ≤ n.choose 2 + m * n := le_trans h_le (Nat.le_add_left _ _)
  zify [h_le2, show 7 ≤ n.choose 2 + n + 6 * m by omega] at h2m hm hn ⊢; nlinarith

/-- Strict comparison with L. Li–X. Li's construction: holds for `m ≥ 2` and `14 + m < 2n`. -/
lemma sharpMK3_gt_liLi_of_lt {n m : ℕ} (hm : 2 ≤ m) (hn : 14 + m < 2 * n) :
    n.choose 2 + n + 6 * m - 7 < n.choose 2 + m * n - (m + 1).choose 2 := by
  have h2m := two_mul_choose_two_succ m; have h_le : (m + 1).choose 2 ≤ m * n := by nlinarith
  have h_le2 : (m + 1).choose 2 ≤ n.choose 2 + m * n := le_trans h_le (Nat.le_add_left _ _)
  zify [h_le2, show 7 ≤ n.choose 2 + n + 6 * m by omega] at h2m hm hn ⊢; nlinarith

/-- Boundary witness at `(m, n) = (2, 8)` (`n = 7 + m / 2`), where both sides equal `41`. -/
lemma sharpMK3_eq_liLi_two_eight :
    Nat.choose 8 2 + 2 * 8 - Nat.choose 3 2 = Nat.choose 8 2 + 8 + 6 * 2 - 7 ∧
      Nat.choose 8 2 + 2 * 8 - Nat.choose 3 2 = 41 := by decide

/-- Graph-level boundary witness at `(m, n) = (2, 8)`: both `sharpMK3Construction 8 2` and
`liLiConstruction 8 2` have `e(G) + c(G) = 41` and admit no proper `2K₃`. -/
theorem sharpMK3_eq_liLi_construction_two_eight :
    #(⊤ : SimpleGraph (Fin 8)).edgeFinset + #(sharpMK3Construction 8 2).colorFinset =
        #(⊤ : SimpleGraph (Fin 8)).edgeFinset + #(liLiConstruction 8 2).colorFinset ∧
      #(⊤ : SimpleGraph (Fin 8)).edgeFinset + #(sharpMK3Construction 8 2).colorFinset = 41 ∧
      ¬ HasProperMK3 (sharpMK3Construction 8 2) 2 ∧
      ¬ HasProperMK3 (liLiConstruction 8 2) 2 := by
  have h1 : #(⊤ : SimpleGraph (Fin 8)).edgeFinset +
      #(sharpMK3Construction 8 2).colorFinset = 41 := by
    rw [card_edgeFinset_add_card_colorFinset_sharpMK3Construction (by decide) (by decide)]
    decide
  have h2 : #(⊤ : SimpleGraph (Fin 8)).edgeFinset +
      #(liLiConstruction 8 2).colorFinset = 41 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin,
      card_colorFinset_liLiConstruction (by decide) (by decide)]
    decide
  exact ⟨h1.trans h2.symm, h1, not_hasProperMK3_sharpMK3Construction (by decide),
    not_hasProperMK3_liLiConstruction (by decide)⟩

/-- For all `m ≥ 2` and `n ≥ 5m`, `sharpMK3Construction n m` meets or exceeds the L. Li–X. Li
conjectured threshold `(n + 1).choose 2 + 6m - 6`. -/
theorem liLiBound_le_sharpMK3 {n m : ℕ} (hm : 2 ≤ m) (hn : 5 * m ≤ n) :
    (n + 1).choose 2 + 6 * m - 6 ≤
      #(⊤ : SimpleGraph (Fin n)).edgeFinset + #(sharpMK3Construction n m).colorFinset := by
  have hchoose : (n + 1).choose 2 = n.choose 2 + n := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  rw [card_edgeFinset_add_card_colorFinset_sharpMK3Construction (by omega) (by omega), hchoose]
  have hgt := sharpMK3_gt_liLi_of_lt hm (by omega : 14 + m < 2 * n); omega

/-- Concrete counterexample to the L. Li–X. Li conjecture at `m = 2, n = 10`:
`e(G) + c(G) = 45 + 17 = 62 > 61 = 11.choose 2 + 6 * 2 - 6`, yet `¬ HasProperMK3 G 2`. -/
theorem counterexample_liLiConjecture_ten_two :
    #(⊤ : SimpleGraph (Fin 10)).edgeFinset + #(sharpMK3Construction 10 2).colorFinset = 62 ∧
      Nat.choose 11 2 + 6 * 2 - 6 = 61 ∧ ¬ HasProperMK3 (sharpMK3Construction 10 2) 2 := by
  refine ⟨?_, by decide, not_hasProperMK3_sharpMK3Construction (by decide)⟩
  rw [card_edgeFinset_add_card_colorFinset_sharpMK3Construction (by decide) (by decide)]; decide

/-- **Disproof of the L. Li–X. Li conjecture**: `liLiConjecture` is false. -/
theorem not_liLiConjecture : ¬ liLiConjecture := by
  intro h; obtain ⟨he, hthr, hno⟩ := counterexample_liLiConjecture_ten_two
  have hbound : (Fintype.card (Fin 10) + 1).choose 2 + 6 * 2 - 6 ≤
      #(⊤ : SimpleGraph (Fin 10)).edgeFinset + #(sharpMK3Construction 10 2).colorFinset := by
    rw [Fintype.card_fin, he, hthr]; decide
  exact hno (h (sharpMK3Construction 10 2) (by decide) (by decide) hbound)

end SharpMK3Construction

section JoinTuranRainbow

/-- Edge color between vertices `x` and `y` in `joinTuranRainbowConstruction n m`. -/
def joinTuranRainbowColor (n m x y : ℕ) : ℕ :=
  let a := n - (3 * m - 1); let u := min x y; let v := max x y
  if v < a then u else if u < a then a - 1 else a + u * n + v

/-- Third proper-`mK₃`-free coloring on `Kₙ` for `n < 5m - 2`: join of `T_{n - 3m + 1}` and a
rainbow `K_{3m - 1}`, with one shared new color on all cross edges. -/
def joinTuranRainbowConstruction (n m : ℕ) : (⊤ : SimpleGraph (Fin n)).EdgeLabeling ℕ :=
  EdgeLabeling.mk (fun i j _ ↦ joinTuranRainbowColor n m i.1 j.1)
    (fun i j _ ↦ by simp only [joinTuranRainbowColor, min_comm j.1 i.1, max_comm j.1 i.1])

/-- Definitional expansion of `joinTuranRainbowConstruction`. -/
lemma joinTuranRainbowConstruction_def (n m : ℕ) :
    joinTuranRainbowConstruction n m =
      EdgeLabeling.mk (fun i j _ ↦ joinTuranRainbowColor n m i.1 j.1)
        (fun i j _ ↦ by simp only [joinTuranRainbowColor, min_comm j.1 i.1, max_comm j.1 i.1]) :=
  rfl

/-- Color of edge `s(i, j)` in `joinTuranRainbowConstruction n m`. -/
@[simp, grind =]
lemma joinTuranRainbowConstruction_get {n m : ℕ} (i j : Fin n) (h : i ≠ j) :
    (joinTuranRainbowConstruction n m).get i j h = joinTuranRainbowColor n m i.1 j.1 := rfl

private lemma card_colorFinset_joinTuranRainbow_partB {n m : ℕ} (hmn : 3 * m - 1 ≤ n) :
    #(((topPairs n).filter fun p ↦ n - (3 * m - 1) ≤ p.1).image
        fun p ↦ joinTuranRainbowColor n m p.1 p.2) = (3 * m - 1).choose 2 := by
  let a := n - (3 * m - 1); let PB := (topPairs n).filter fun p ↦ a ≤ p.1
  let f := fun p : ℕ × ℕ ↦ joinTuranRainbowColor n m p.1 p.2
  have hf_inj : Set.InjOn f (PB : Set (ℕ × ℕ)) := by
    rintro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 h
    simp only [PB, Finset.mem_coe, Finset.mem_filter, mem_topPairs] at h1 h2
    obtain ⟨⟨_, hy1, hxy1⟩, _⟩ := h1; obtain ⟨⟨_, hy2, hxy2⟩, _⟩ := h2
    dsimp only [f, joinTuranRainbowColor] at h
    rw [min_eq_left hxy1.le, max_eq_right hxy1.le, min_eq_left hxy2.le, max_eq_right hxy2.le] at h
    split_ifs at h <;> try omega
    obtain ⟨hx, hy⟩ := mul_add_inj hy1 hy2 (by omega : x₁ * n + y₁ = x₂ * n + y₂)
    ext <;> assumption
  have hPB_bij : PB = (topPairs (3 * m - 1)).image fun p ↦ (p.1 + a, p.2 + a) := by
    ext ⟨x, y⟩
    simp only [PB, Finset.mem_filter, mem_topPairs, Finset.mem_image, Prod.exists, Prod.mk.injEq]
    exact ⟨fun ⟨⟨hx, hy, hxy⟩, hax⟩ ↦ ⟨x - a, y - a, ⟨by omega, by omega, by omega⟩, by omega,
        by omega⟩,
      fun ⟨u, v, ⟨hu, hv, huv⟩, hx, hy⟩ ↦ ⟨⟨by omega, by omega, by omega⟩, by omega⟩⟩
  have hshift_inj : Function.Injective (fun p : ℕ × ℕ ↦ (p.1 + a, p.2 + a)) := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h; simp only [Prod.mk.injEq] at h; ext <;> omega
  rw [Finset.card_image_of_injOn hf_inj, hPB_bij, Finset.card_image_of_injective _ hshift_inj,
    card_topPairs]

/-- Number of colors used by `joinTuranRainbowConstruction n m` when `m ≥ 1` and `n ≥ 3m`. -/
theorem card_colorFinset_joinTuranRainbowConstruction {n m : ℕ} (hm : 1 ≤ m) (hn : 3 * m ≤ n) :
    #(joinTuranRainbowConstruction n m).colorFinset = n - 3 * m + (3 * m - 1).choose 2 + 1 := by
  let a := n - (3 * m - 1)
  have ha_pos : 1 ≤ a := by omega
  have ha_lt : a < n := by omega
  have himg : (joinTuranRainbowConstruction n m).colorFinset =
      (topPairs n).image fun p ↦ joinTuranRainbowColor n m p.1 p.2 :=
    colorFinset_eq_image_topPairs (joinTuranRainbowColor n m) fun _ _ _ _ ↦ rfl
  let PA := (topPairs n).filter fun p ↦ p.2 < a
  let PAB := (topPairs n).filter fun p ↦ p.1 < a ∧ a ≤ p.2
  let PB := (topPairs n).filter fun p ↦ a ≤ p.1
  have hP_part : topPairs n = PA ∪ (PAB ∪ PB) := by
    ext p; simp only [PA, PAB, PB, Finset.mem_union, Finset.mem_filter]; grind
  let f := fun p : ℕ × ℕ ↦ joinTuranRainbowColor n m p.1 p.2
  have hPA_img : PA.image f = Finset.range (a - 1) :=
    image_filter_lt_eq_range (Nat.sub_le _ _) (joinTuranRainbowColor n m) fun x y hxy hy ↦ by
      dsimp only [joinTuranRainbowColor]
      rw [min_eq_left hxy.le, max_eq_right hxy.le, ite_eq_left_iff.mpr fun h ↦ absurd hy h]
  have hPAB_img : PAB.image f = {a - 1} := by
    ext r; simp only [PAB, f, Finset.mem_image, Finset.mem_filter, mem_topPairs, Prod.exists,
      Finset.mem_singleton]
    constructor
    · rintro ⟨x, y, ⟨⟨_, _, hxy⟩, hx, hy⟩, rfl⟩
      dsimp only [joinTuranRainbowColor]; rw [min_eq_left hxy.le, max_eq_right hxy.le]
      split_ifs <;> omega
    · rintro rfl; refine ⟨0, a, ⟨⟨by omega, ha_lt, ha_pos⟩, ha_pos, le_rfl⟩, ?_⟩
      dsimp only [joinTuranRainbowColor]
      rw [min_eq_left (Nat.zero_le a), max_eq_right (Nat.zero_le a)]
      split_ifs <;> omega
  have hPB_card : #(PB.image f) = (3 * m - 1).choose 2 :=
    card_colorFinset_joinTuranRainbow_partB (by omega)
  have hdisj1 : Disjoint (PA.image f) (PAB.image f ∪ PB.image f) := by
    rw [Finset.disjoint_left, hPA_img]; intro r hr h2; rw [Finset.mem_range] at hr
    rcases Finset.mem_union.mp h2 with hab | hb
    · rw [hPAB_img, Finset.mem_singleton] at hab; omega
    · rw [Finset.mem_image] at hb; obtain ⟨⟨x, y⟩, hp, rfl⟩ := hb
      simp only [PB, Finset.mem_filter, mem_topPairs] at hp
      dsimp only [f, joinTuranRainbowColor] at hr
      rw [min_eq_left hp.1.2.2.le, max_eq_right hp.1.2.2.le] at hr
      split_ifs at hr <;> omega
  have hdisj2 : Disjoint (PAB.image f) (PB.image f) := by
    rw [Finset.disjoint_left, hPAB_img]; intro r hr hb
    rw [Finset.mem_singleton] at hr; rw [Finset.mem_image] at hb
    obtain ⟨⟨x, y⟩, hp, hxy⟩ := hb; simp only [PB, Finset.mem_filter, mem_topPairs] at hp
    dsimp only [f, joinTuranRainbowColor] at hxy
    rw [min_eq_left hp.1.2.2.le, max_eq_right hp.1.2.2.le] at hxy; split_ifs at hxy <;> omega
  rw [himg, hP_part, Finset.image_union, Finset.image_union,
    Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
    hPA_img, Finset.card_range, hPAB_img, Finset.card_singleton, hPB_card]; omega

/-- Boundary check at `n = 3m - 1`: `T₀` and the cross-edge set are empty, leaving
`(3m - 1).choose 2` colors. -/
lemma card_colorFinset_joinTuranRainbowConstruction_boundary {m : ℕ} :
    #(joinTuranRainbowConstruction (3 * m - 1) m).colorFinset = (3 * m - 1).choose 2 := by
  have himg : (joinTuranRainbowConstruction (3 * m - 1) m).colorFinset =
      (topPairs (3 * m - 1)).image fun p ↦ joinTuranRainbowColor (3 * m - 1) m p.1 p.2 :=
    colorFinset_eq_image_topPairs (joinTuranRainbowColor (3 * m - 1) m) fun _ _ _ _ ↦ rfl
  have hPB : (topPairs (3 * m - 1)).filter (fun p ↦ (3 * m - 1) - (3 * m - 1) ≤ p.1) =
      topPairs (3 * m - 1) := by ext p; simp
  rw [himg, ← hPB]; exact card_colorFinset_joinTuranRainbow_partB le_rfl

/-- `joinTuranRainbowConstruction n m` admits no proper `mK₃` for any `m ≥ 1`. -/
theorem not_hasProperMK3_joinTuranRainbowConstruction {n m : ℕ} (hm : 1 ≤ m) :
    ¬ HasProperMK3 (joinTuranRainbowConstruction n m) m := by
  rw [hasProperMK3_iff_triangles]; rintro ⟨u, v, w, htri, hdisj⟩
  let a := n - (3 * m - 1)
  have hge : ∀ i : Fin m, a ≤ (u i).1 ∧ a ≤ (v i).1 ∧ a ≤ (w i).1 := by
    intro i; obtain ⟨huv, huw, hvw, hc₁, hc₂, hc₃⟩ := htri i
    have hcross : ∀ (p q : Fin n) (hpq : p ≠ q),
        (p.1 < a ∧ a ≤ q.1) ∨ (q.1 < a ∧ a ≤ p.1) →
        (joinTuranRainbowConstruction n m).get p q hpq = a - 1 := by
      rintro p q hpq (⟨hp, hq⟩ | ⟨hq, hp⟩) <;>
        · dsimp only [joinTuranRainbowConstruction_get, joinTuranRainbowColor]; split_ifs <;> omega
    by_cases hx : (u i).1 < a <;> by_cases hy : (v i).1 < a <;> by_cases hz : (w i).1 < a
    · exfalso; refine no_rainbow_of_min_coloring (n := n) (k := a) huv huw hvw hx hy hz
        (fun p q hpq hp hq ↦ ?_) hc₁ hc₂ hc₃
      dsimp only [joinTuranRainbowConstruction_get, joinTuranRainbowColor]
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd (max_lt_iff.mpr ⟨hp, hq⟩) hn]
    · exact absurd ((hcross _ _ huw (Or.inl ⟨hx, Nat.not_lt.mp hz⟩)).trans
        (hcross _ _ hvw (Or.inl ⟨hy, Nat.not_lt.mp hz⟩)).symm) hc₃
    · exact absurd ((hcross _ _ huv (Or.inl ⟨hx, Nat.not_lt.mp hy⟩)).trans
        (hcross _ _ hvw (Or.inr ⟨hz, Nat.not_lt.mp hy⟩)).symm) hc₂
    · exact absurd ((hcross _ _ huv (Or.inl ⟨hx, Nat.not_lt.mp hy⟩)).trans
        (hcross _ _ huw (Or.inl ⟨hx, Nat.not_lt.mp hz⟩)).symm) hc₁
    · exact absurd ((hcross _ _ huv (Or.inr ⟨hy, Nat.not_lt.mp hx⟩)).trans
        (hcross _ _ huw (Or.inr ⟨hz, Nat.not_lt.mp hx⟩)).symm) hc₁
    · exact absurd ((hcross _ _ huv (Or.inr ⟨hy, Nat.not_lt.mp hx⟩)).trans
        (hcross _ _ hvw (Or.inl ⟨hy, Nat.not_lt.mp hz⟩)).symm) hc₂
    · exact absurd ((hcross _ _ huw (Or.inr ⟨hz, Nat.not_lt.mp hx⟩)).trans
        (hcross _ _ hvw (Or.inr ⟨hz, Nat.not_lt.mp hy⟩)).symm) hc₃
    · exact ⟨Nat.not_lt.mp hx, Nat.not_lt.mp hy, Nat.not_lt.mp hz⟩
  let pick3 : Fin m × Fin 3 → Fin n | (i, 0) => u i | (i, 1) => v i | (i, 2) => w i
  have hpick3_ge : ∀ p : Fin m × Fin 3, a ≤ (pick3 p).1 := by
    rintro ⟨i, k⟩; fin_cases k; exacts [(hge i).1, (hge i).2.1, (hge i).2.2]
  have hpick3_inj : Function.Injective pick3 := by
    rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ h; by_cases hi : i₁ = i₂
    · subst hi; obtain ⟨huv, huw, hvw, -⟩ := htri i₁
      fin_cases k₁ <;> fin_cases k₂ <;> dsimp only [pick3] at h
      all_goals first | rfl | exact absurd h huv | exact absurd h huv.symm |
        exact absurd h huw | exact absurd h huw.symm | exact absurd h hvw |
        exact absurd h hvw.symm
    · exfalso
      have hm1 : pick3 (i₁, k₁) ∈ ({u i₁, v i₁, w i₁} : Set (Fin n)) := by
        fin_cases k₁ <;> simp [pick3]
      have hm2 : pick3 (i₂, k₂) ∈ ({u i₂, v i₂, w i₂} : Set (Fin n)) := by
        fin_cases k₂ <;> simp [pick3]
      exact Set.disjoint_left.mp (hdisj hi) hm1 (h ▸ hm2)
  let slot : Fin m × Fin 3 → Fin (3 * m - 1) :=
    fun p ↦ ⟨(pick3 p).1 - a, by have h1 := hpick3_ge p; have h2 := (pick3 p).2; omega⟩
  have hslot_inj : Function.Injective slot := by
    intro p q hpq; apply hpick3_inj; apply Fin.ext
    have h1 := hpick3_ge p; have h2 := hpick3_ge q
    have h3 : (pick3 p).1 - a = (pick3 q).1 - a := congrArg Fin.val hpq; omega
  have hcard := Fintype.card_le_of_injective slot hslot_inj
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard; omega

/-- Algebraic formula for twice the color count of `joinTuranRainbowConstruction n m`:
`2 * c(G) = 2 * (n + 2) + 9m² - 15m` for `m ≥ 1` and `n ≥ 3m`. -/
lemma card_colorFinset_joinTuranRainbow_formula {n m : ℕ} (hm : 1 ≤ m) (hn : 3 * m ≤ n) :
    2 * #(joinTuranRainbowConstruction n m).colorFinset = 2 * (n + 2) + 9 * m ^ 2 - 15 * m := by
  rw [card_colorFinset_joinTuranRainbowConstruction hm hn]
  have h2 : 2 * (3 * m - 1).choose 2 = (3 * m - 1) * (3 * m - 2) := by
    rw [two_mul_choose_two, Nat.sub_sub]
  zify [hn, show 1 ≤ 3 * m by omega, show 2 ≤ 3 * m by omega,
    show 15 * m ≤ 2 * (n + 2) + 9 * m ^ 2 by nlinarith] at h2 hm hn ⊢; nlinarith

/-- For `m ≥ 1` and `3m ≤ n ≤ 5m - 2`, `joinTuranRainbowConstruction` uses at least as many
colors as `sharpMK3Construction`. -/
theorem sharpMK3_le_joinTuranRainbow {n m : ℕ} (hm : 1 ≤ m) (hn : 3 * m ≤ n)
    (hn' : n ≤ 5 * m - 2) :
    #(sharpMK3Construction n m).colorFinset ≤ #(joinTuranRainbowConstruction n m).colorFinset := by
  rw [card_colorFinset_sharpMK3Construction hm (by omega),
    card_colorFinset_joinTuranRainbowConstruction hm hn]
  have h2m := two_mul_choose_two_succ m
  have h2k : 2 * (3 * m - 1).choose 2 = (3 * m - 1) * (3 * m - 2) := by
    rw [two_mul_choose_two, Nat.sub_sub]
  have hle : (m + 1).choose 2 ≤ m * n := by nlinarith
  zify [hle, hn, show 1 ≤ 3 * m by omega, show 2 ≤ 3 * m by omega,
    show 2 ≤ 5 * m by omega] at h2m h2k hm hn hn' ⊢; nlinarith

/-- For `m ≥ 2` and `3m ≤ n < 5m - 2`, `joinTuranRainbowConstruction` uses strictly more colors
than `sharpMK3Construction`. -/
theorem sharpMK3_lt_joinTuranRainbow {n m : ℕ} (hm : 2 ≤ m) (hn : 3 * m ≤ n)
    (hn' : n < 5 * m - 2) :
    #(sharpMK3Construction n m).colorFinset < #(joinTuranRainbowConstruction n m).colorFinset := by
  rw [card_colorFinset_sharpMK3Construction (by omega) (by omega),
    card_colorFinset_joinTuranRainbowConstruction (by omega) hn]
  have h2m := two_mul_choose_two_succ m
  have h2k : 2 * (3 * m - 1).choose 2 = (3 * m - 1) * (3 * m - 2) := by
    rw [two_mul_choose_two, Nat.sub_sub]
  have hle : (m + 1).choose 2 ≤ m * n := by nlinarith
  zify [hle, hn, show 1 ≤ 3 * m by omega, show 2 ≤ 3 * m by omega,
    show 2 ≤ 5 * m by omega] at h2m h2k hm hn hn' ⊢; nlinarith

end JoinTuranRainbow

end Papers.arxiv_2402_18053
