module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanmay Inamdar, "A Ramsey theorem for the
   reals", arXiv:2405.18431, https://arxiv.org/abs/2405.18431. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18431.LeftSeparation
public import Papers.arxiv_2405_18431.MainLemma
public import Papers.arxiv_2405_18431.MetricColorings

import PaperLib.Combinatorics.GraphMinor.ThomassenRayPacking

/-!
# Main Results: Theorem A, Corollary B, Sierpiński 1933, Corollary C, and Corollary E

This module formalizes the main theorems and corollaries of Tanmay C. Inamdar's
*A Ramsey theorem for the reals*, under standard Lean axioms:

- **Theorem A** (`theoremA_reals`, `theoremA_reals_subset`, `theoremA_reals_ambient`): every
  uncountable set of reals $X$ contains a subspace $Y \subseteq X$ homeomorphic to $\mathbb{Q}$ on
  which any finite pair coloring takes at most two colors.
- **Corollary B & Galvin's Conjecture** (`corollaryB_reals`, `GalvinsConjecture`,
  `galvinsConjecture_def`, `galvinsConjecture_holds`): resolution of Galvin's 1970 conjecture in
  ZFC.
- **Ramsey's Theorem (1928)** (`ramsey_nat_pairs`): infinite Ramsey theorem for finite pair
  colorings of $\mathbb{N}$.
- **Sierpiński's Colorings (1933)** (`sierpinskiRealColoring`, `sierpinskiRatColoring`): explicit
  well-order pair 2-colorings witnessing optimality of two colors on $\mathbb{R}$ and
  $\mathbb{Q}$.
- **Corollary C** (`corollaryCRelations`, `corollaryC_counterexample`,
  `corollaryC_counterexample_default`, `corollaryC_repaired_32`, `corollaryC_repaired_32_sharp`):
  refutation of the 20-relation statement in the source paper via Sierpiński's symmetric relation,
  paired with the sharp 32-relation theorem.
- **Corollary E** (`corollaryE_metric`, `not_isSigmaDiscreteSubspace_real`): every
  non-$\sigma$-discrete metric space satisfies the 2-color partition relation for topological
  copies of $\mathbb{Q}$.

## Source correspondence

- `main.tex` (`arXiv:2405.18431`, Section 1):
  - Theorem A (`main.tex:131-134, 227-229`): `theoremA_reals`, `theoremA_reals_subset`,
    `theoremA_reals_ambient`.
  - Corollary B (`main.tex:136-137`) and Galvin's Conjecture (`main.tex:168-169`):
    `corollaryB_reals`, `GalvinsConjecture`, `galvinsConjecture_def`, `galvinsConjecture_holds`.
  - Ramsey's Theorem 1928 (`main.tex:141-142`): `ramsey_nat_pairs`.
  - Sierpiński 1933 (`main.tex:145-156`): `sierpinskiRealColoring`, `sierpinskiRatColoring` and
    their `pairImage` / `not_exists_monochromatic` theorems.
  - Corollary C (`main.tex:205-208`): `corollaryCRelations`, `corollaryC_counterexample`,
    `corollaryC_counterexample_default`, `corollaryC_repaired_32`, `corollaryC_repaired_32_sharp`.
  - Corollary E (`main.tex:245-246`): `corollaryE_metric`, `not_isSigmaDiscreteSubspace_real`.

## Formalization Notes

- `main.tex:205-208` (Corollary C): the source paper lists only 20 relations for binary relations
  restricted to $Y \simeq \mathbb{Q}$; Sierpiński's symmetric relation
  $E_1(x, y) \iff (x < y \land x <^* y) \lor (y < x \land y <^* x)$ refutes all 20 relations
  (`corollaryC_counterexample`), and the sharp classification requires all $2^5 = 32$ Boolean
  combinations of $=$, $< \cap <^*$, $> \cap >^*$, $< \cap >^*$, and $> \cap <^*$
  (`corollaryC_repaired_32`, `corollaryC_repaired_32_sharp`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2405_18431

open Set TopologicalSpace

universe u

/-! ### Theorem A, Corollary B, and Galvin's Conjecture -/

section TheoremAAndCorollaryB

private def subtypeImageHomeomorph {X : Type*} [TopologicalSpace X] {S : Set X} (T : Set S) :
    T ≃ₜ (Subtype.val '' T : Set X) where
  toFun x := ⟨x.1.1, x.1, x.2, rfl⟩
  invFun y :=
    ⟨⟨y.1, (Subtype.coe_image_subset S T) y.2⟩, by
      rcases y.2 with ⟨x, hx, hxy⟩
      have hsub : x = ⟨y.1, Subtype.coe_image_subset S T y.2⟩ := Subtype.ext hxy
      exact hsub ▸ hx⟩
  left_inv x := Subtype.ext (Subtype.ext rfl)
  right_inv y := Subtype.ext rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- **Theorem A** (subtype coloring): every uncountable set of reals $X$ contains a subspace
$Y \subseteq X$ homeomorphic to $\mathbb{Q}$ on which any finite pair coloring takes at most
two colors. -/
theorem theoremA_reals {X : Set ℝ} (hX : ¬ X.Countable) {K : ℕ} (hK : 0 < K)
    (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K) :
    ∃ Y : Set X, Nonempty (Y ≃ₜ ℚ) ∧ (pairImage c Y).encard ≤ 2 :=
  exists_homeomorph_rat_encard_le_two_of_regular_not_isLeftSeparated
    (not_isLeftSeparated_uncountable_real_subset hX)
    (SecondCountableTopology.hasPointCountableBasis X) hK c

/-- **Theorem A** (ambient subset with subtype coloring): every uncountable set
$X \subseteq \mathbb{R}$ contains a subset $Y \subseteq X$ homeomorphic to $\mathbb{Q}$ on which
any finite pair coloring of $X$ takes at most two colors. -/
theorem theoremA_reals_subset {X : Set ℝ} (hX : ¬ X.Countable) {K : ℕ} (hK : 0 < K)
    (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K) :
    ∃ Y ⊆ X, Nonempty (Y ≃ₜ ℚ) ∧ (pairImage c (Subtype.val ⁻¹' Y)).encard ≤ 2 := by
  obtain ⟨Y₀, ⟨e⟩, hc⟩ := theoremA_reals hX hK c
  refine ⟨Subtype.val '' Y₀, Subtype.coe_image_subset X Y₀,
    ⟨(subtypeImageHomeomorph Y₀).symm.trans e⟩, ?_⟩
  rwa [Subtype.val_injective.preimage_image Y₀]

/-- **Theorem A** (ambient coloring on $\mathbb{R}$): for any uncountable $X \subseteq \mathbb{R}$
and any finite pair coloring $c : [\mathbb{R}]^2 \to \mathrm{Fin}\,K$ ($K > 0$), there exists
$Y \subseteq X$ homeomorphic to $\mathbb{Q}$ on which $c$ takes at most two colors. -/
theorem theoremA_reals_ambient {X : Set ℝ} (hX : ¬ X.Countable) {K : ℕ} (hK : 0 < K)
    (c : {s : Sym2 ℝ // ¬ s.IsDiag} → Fin K) :
    ∃ Y ⊆ X, Nonempty (Y ≃ₜ ℚ) ∧ (pairImage c Y).encard ≤ 2 := by
  let cX : {s : Sym2 X // ¬ s.IsDiag} → Fin K := fun ⟨s, hs⟩ ↦
    c ⟨s.map Subtype.val, by
      induction s using Sym2.ind with
      | _ a b =>
        change ¬ (s(a.1, b.1)).IsDiag
        rw [Sym2.mk_isDiag_iff]
        exact fun h ↦ hs (Sym2.mk_isDiag_iff.mpr (Subtype.ext h))⟩
  obtain ⟨Y, hYX, hY, hcY⟩ := theoremA_reals_subset hX hK cX
  have himg : pairImage c Y = pairImage cX (Subtype.val ⁻¹' Y) := by
    ext a
    simp only [mem_pairImage_iff, mem_preimage]
    constructor
    · rintro ⟨x, hx, y, hy, hne, rfl⟩
      exact ⟨⟨x, hYX hx⟩, hx, ⟨y, hYX hy⟩, hy, fun h ↦ hne (congrArg Subtype.val h), rfl⟩
    · rintro ⟨x, hx, y, hy, hne, rfl⟩
      exact ⟨x.1, hx, y.1, hy, fun h ↦ hne (Subtype.ext h), rfl⟩
  exact ⟨Y, hYX, hY, himg ▸ hcY⟩

/-- **Corollary B**: for every positive natural number $K$ and every pair coloring
$c : [\mathbb{R}]^2 \to \mathrm{Fin}\,K$, there is a set $Y \subseteq \mathbb{R}$ homeomorphic
to $\mathbb{Q}$ on which $c$ takes at most two colors. -/
theorem corollaryB_reals {K : ℕ} (hK : 0 < K) (c : {s : Sym2 ℝ // ¬ s.IsDiag} → Fin K) :
    ∃ Y : Set ℝ, Nonempty (Y ≃ₜ ℚ) ∧ (pairImage c Y).encard ≤ 2 := by
  have huniv : ¬ (Set.univ : Set ℝ).Countable := by
    intro h
    exact not_countable (countable_univ_iff.mp h)
  obtain ⟨Y, _, hY, hc⟩ := theoremA_reals_ambient huniv hK c
  exact ⟨Y, hY, hc⟩

/-- **Galvin's Conjecture** (1970): every finite pair coloring of the reals admits a subspace
homeomorphic to $\mathbb{Q}$ on which at most two colors appear. -/
def GalvinsConjecture : Prop :=
  ∀ (K : ℕ), 0 < K → ∀ c : {s : Sym2 ℝ // ¬ s.IsDiag} → Fin K,
    ∃ Y : Set ℝ, Nonempty (Y ≃ₜ ℚ) ∧ (pairImage c Y).encard ≤ 2

/-- Definitional unfolding of `GalvinsConjecture`. -/
theorem galvinsConjecture_def :
    GalvinsConjecture =
      (∀ (K : ℕ), 0 < K → ∀ c : {s : Sym2 ℝ // ¬ s.IsDiag} → Fin K,
        ∃ Y : Set ℝ, Nonempty (Y ≃ₜ ℚ) ∧ (pairImage c Y).encard ≤ 2) := by
  rfl

/-- Resolution of Galvin's Conjecture in ZFC (Corollary B). -/
theorem galvinsConjecture_holds : GalvinsConjecture :=
  fun _ hK c ↦ corollaryB_reals hK c

end TheoremAAndCorollaryB

/-! ### Ramsey's Theorem for Pairs (1928) -/

section Ramsey1928

/-- **Ramsey's theorem for pairs** (1928): for every positive natural number $K$ and coloring
$c : [\mathbb{N}]^2 \to \mathrm{Fin}\,K$, there is an infinite $Y \subseteq \mathbb{N}$ on which
$c$ takes a single color. -/
theorem ramsey_nat_pairs {K : ℕ} (hK : 0 < K) (c : {s : Sym2 ℕ // ¬ s.IsDiag} → Fin K) :
    ∃ Y : Set ℕ, Y.Infinite ∧ (pairImage c Y).encard = 1 := by
  let c' : ℕ → ℕ → Fin K := fun i j ↦
    if h : i = j then ⟨0, hK⟩ else c ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr h⟩
  obtain ⟨col, f, hf_mono, hf_col⟩ := SimpleGraph.ramsey_two c'
  let Y : Set ℕ := Set.range f
  have hpair : pairImage c Y = {col} := by
    ext a
    simp only [mem_pairImage_iff, mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hne, rfl⟩
      have hij : i ≠ j := fun heq ↦ hne (congrArg f heq)
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hval : c ⟨s(f i, f j), Sym2.mk_isDiag_iff.not.mpr hne⟩ = c' (f i) (f j) := by
          simp [c', hne]
        exact hval.trans (hf_col i j hlt)
      · have hsub : (⟨s(f i, f j), Sym2.mk_isDiag_iff.not.mpr hne⟩ :
            {s : Sym2 ℕ // ¬ s.IsDiag}) =
            ⟨s(f j, f i), Sym2.mk_isDiag_iff.not.mpr hne.symm⟩ :=
          Subtype.ext Sym2.eq_swap
        have hval : c ⟨s(f j, f i), Sym2.mk_isDiag_iff.not.mpr hne.symm⟩ = c' (f j) (f i) := by
          simp [c', hne.symm]
        exact (congrArg c hsub).trans (hval.trans (hf_col j i hgt))
    · rintro rfl
      have hlt : f 0 < f 1 := hf_mono Nat.zero_lt_one
      refine ⟨f 0, ⟨0, rfl⟩, f 1, ⟨1, rfl⟩, hlt.ne, ?_⟩
      have hval : c ⟨s(f 0, f 1), Sym2.mk_isDiag_iff.not.mpr hlt.ne⟩ = c' (f 0) (f 1) := by
        simp [c', hlt.ne]
      exact hval.trans (hf_col 0 1 Nat.zero_lt_one)
  exact ⟨Y, Set.infinite_range_of_injective hf_mono.injective, hpair ▸ Set.encard_singleton col⟩

end Ramsey1928

/-! ### Sierpiński's Optimality Colorings (1933) -/

section Sierpinski1933

private noncomputable def sierpinskiOrderColoring {α : Type*} [LinearOrder α]
    (r : α → α → Prop) : {s : Sym2 α // ¬ s.IsDiag} → Fin 2 := by
  classical
  exact fun s ↦ Sym2.lift
    ⟨fun x y ↦ if (x < y ∧ r x y) ∨ (y < x ∧ r y x) then 0 else 1,
      fun x y ↦ by simp only [or_comm]⟩ s.1

private lemma sierpinskiOrderColoring_apply {α : Type*} [LinearOrder α]
    (r : α → α → Prop) {x y : α} (hxy : x < y) (h : ¬ (s(x, y)).IsDiag) :
    sierpinskiOrderColoring r ⟨s(x, y), h⟩ =
      @ite (Fin 2) (r x y) (Classical.propDecidable (r x y)) 0 1 := by
  classical
  simp only [sierpinskiOrderColoring, Sym2.lift_mk]
  have hyx : ¬ y < x := hxy.not_gt
  simp [hxy, hyx]

private lemma pairImage_sierpinskiOrderColoring_of_strictMono_int {α : Type*} [LinearOrder α]
    (r : α → α → Prop) (hr : IsWellOrder α r) (Y : Set α)
    (f : ℤ → α) (hf_mem : ∀ n : ℤ, f n ∈ Y) (hf_mono : StrictMono f) :
    pairImage (sierpinskiOrderColoring r) Y = Set.univ := by
  classical
  let _ : IsWellOrder α r := hr
  have hhit0 : (0 : Fin 2) ∈ pairImage (sierpinskiOrderColoring r) Y := by
    obtain ⟨_, ⟨n, rfl⟩, hmin⟩ :=
      hr.wf.has_min (Set.range fun k : ℕ ↦ f k) ⟨f 0, 0, rfl⟩
    have hlt : f n < f (n + 1 : ℕ) := hf_mono (by omega)
    have hnot : ¬ r (f (n + 1 : ℕ)) (f n) := hmin (f (n + 1 : ℕ)) ⟨n + 1, rfl⟩
    have hrxy : r (f n) (f (n + 1 : ℕ)) :=
      (trichotomous_of r (f n) (f (n + 1 : ℕ))).resolve_right
        (fun h ↦ h.elim (fun heq ↦ hlt.ne heq) hnot)
    refine (mem_pairImage_iff _ Y 0).mpr
      ⟨f n, hf_mem n, f ((n + 1 : ℕ) : ℤ), hf_mem ((n + 1 : ℕ) : ℤ), hlt.ne, ?_⟩
    rw [sierpinskiOrderColoring_apply r hlt, ite_eq_left_iff.mpr fun h ↦ (h hrxy).elim]
  have hhit1 : (1 : Fin 2) ∈ pairImage (sierpinskiOrderColoring r) Y := by
    obtain ⟨_, ⟨n, rfl⟩, hmin⟩ :=
      hr.wf.has_min (Set.range fun k : ℕ ↦ f (-(k : ℤ))) ⟨f 0, 0, by simp⟩
    have hlt : f (-((n + 1 : ℕ) : ℤ)) < f (-(n : ℤ)) := hf_mono (by omega)
    have hnot : ¬ r (f (-((n + 1 : ℕ) : ℤ))) (f (-(n : ℤ))) :=
      hmin (f (-((n + 1 : ℕ) : ℤ))) ⟨n + 1, rfl⟩
    refine (mem_pairImage_iff _ Y 1).mpr
      ⟨f (-((n + 1 : ℕ) : ℤ)), hf_mem _, f (-(n : ℤ)), hf_mem _, hlt.ne, ?_⟩
    rw [sierpinskiOrderColoring_apply r hlt, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
  rw [eq_univ_iff_forall]
  intro k
  fin_cases k
  · exact hhit0
  · exact hhit1

/-- **Sierpiński's pair coloring on $\mathbb{R}$** (1933): given a well-ordering `r` on
$\mathbb{R}$, for $x < y$ this assigns `0` if `r x y` and `1` if `r y x`. -/
noncomputable def sierpinskiRealColoring (r : ℝ → ℝ → Prop) (_ : IsWellOrder ℝ r) :
    {s : Sym2 ℝ // ¬ s.IsDiag} → Fin 2 :=
  sierpinskiOrderColoring r

/-- Evaluation of `sierpinskiRealColoring` on an ordered pair `x < y`. -/
@[simp]
theorem sierpinskiRealColoring_apply (r : ℝ → ℝ → Prop) (hr : IsWellOrder ℝ r)
    {x y : ℝ} (hxy : x < y) (h : ¬ (s(x, y)).IsDiag) [Decidable (r x y)] :
    sierpinskiRealColoring r hr ⟨s(x, y), h⟩ = if r x y then 0 else 1 := by
  have h0 := sierpinskiOrderColoring_apply r hxy h
  change sierpinskiOrderColoring r ⟨s(x, y), h⟩ = if r x y then 0 else 1
  rw [h0]
  by_cases hrxy : r x y <;> simp [hrxy]

/-- If `x < y` and `r x y`, then `sierpinskiRealColoring` assigns color `0` to `{x, y}`. -/
theorem sierpinskiRealColoring_eq_zero_of_lt (r : ℝ → ℝ → Prop) (hr : IsWellOrder ℝ r)
    {x y : ℝ} (hxy : x < y) (hrxy : r x y) (h : ¬ (s(x, y)).IsDiag) :
    sierpinskiRealColoring r hr ⟨s(x, y), h⟩ = 0 := by
  classical
  rw [sierpinskiRealColoring_apply r hr hxy h, ite_eq_left_iff.mpr fun hc ↦ (hc hrxy).elim]

/-- If `x < y` and `r y x`, then `sierpinskiRealColoring` assigns color `1` to `{x, y}`. -/
theorem sierpinskiRealColoring_eq_one_of_lt (r : ℝ → ℝ → Prop) (hr : IsWellOrder ℝ r)
    {x y : ℝ} (hxy : x < y) (hryx : r y x) (h : ¬ (s(x, y)).IsDiag) :
    sierpinskiRealColoring r hr ⟨s(x, y), h⟩ = 1 := by
  classical
  let _ : IsWellOrder ℝ r := hr
  have hnot : ¬ r x y := fun hrxy ↦ (asymm_of r hrxy) hryx
  rw [sierpinskiRealColoring_apply r hr hxy h, ite_eq_right_iff.mpr fun hc ↦ (hnot hc).elim]

/-- Sierpiński's coloring takes both colors on any set of reals order-isomorphic to
$\mathbb{Z}$. -/
theorem pairImage_sierpinskiRealColoring_of_orderIso_int (r : ℝ → ℝ → Prop)
    (hr : IsWellOrder ℝ r) {Y : Set ℝ} (hY : Nonempty (Y ≃o ℤ)) :
    pairImage (sierpinskiRealColoring r hr) Y = Set.univ := by
  obtain ⟨e⟩ := hY
  exact pairImage_sierpinskiOrderColoring_of_strictMono_int r hr Y
    (fun n ↦ (e.symm n).1) (fun n ↦ (e.symm n).2)
    (fun _ _ hab ↦ e.symm.strictMono hab)

/-- Sierpiński's coloring takes both colors on any set of reals order-isomorphic to
$\mathbb{Q}$. -/
theorem pairImage_sierpinskiRealColoring_of_orderIso_rat (r : ℝ → ℝ → Prop)
    (hr : IsWellOrder ℝ r) {Y : Set ℝ} (hY : Nonempty (Y ≃o ℚ)) :
    pairImage (sierpinskiRealColoring r hr) Y = Set.univ := by
  obtain ⟨e⟩ := hY
  exact pairImage_sierpinskiOrderColoring_of_strictMono_int r hr Y
    (fun n ↦ (e.symm (n : ℚ)).1) (fun n ↦ (e.symm (n : ℚ)).2)
    (fun _ _ hab ↦ e.symm.strictMono (Int.cast_strictMono hab))

/-- Sierpiński's coloring takes both colors on any nonempty dense-in-itself (`Preperfect`) set
of reals (Galvin). -/
theorem pairImage_sierpinskiRealColoring_of_preperfect (r : ℝ → ℝ → Prop)
    (hr : IsWellOrder ℝ r) {Y : Set ℝ} (hYne : Y.Nonempty) (hYp : Preperfect Y) :
    pairImage (sierpinskiRealColoring r hr) Y = Set.univ := by
  obtain ⟨Z, hZY, hZ⟩ := exists_homeomorph_rat_subset_of_preperfect hYne hYp
  obtain ⟨W, hWZ, hW⟩ := exists_orderIso_rat_subset_of_homeomorph_rat hZ
  have hsub : pairImage (sierpinskiRealColoring r hr) W ⊆
      pairImage (sierpinskiRealColoring r hr) Y := by
    intro a ha
    obtain ⟨x, hx, y, hy, hne, rfl⟩ := (mem_pairImage_iff _ W a).mp ha
    exact (mem_pairImage_iff _ Y _).mpr ⟨x, hZY (hWZ hx), y, hZY (hWZ hy), hne, rfl⟩
  rw [pairImage_sierpinskiRealColoring_of_orderIso_rat r hr hW] at hsub
  exact Set.univ_subset_iff.mp hsub

/-- Sierpiński's coloring takes both colors on any set of reals homeomorphic to $\mathbb{Q}$. -/
theorem pairImage_sierpinskiRealColoring_of_homeomorph_rat (r : ℝ → ℝ → Prop)
    (hr : IsWellOrder ℝ r) {Y : Set ℝ} (hY : Nonempty (Y ≃ₜ ℚ)) :
    pairImage (sierpinskiRealColoring r hr) Y = Set.univ := by
  obtain ⟨hYne, _, hYp⟩ := (nonempty_subtype_homeomorph_rat_iff_preperfect Y).mp hY
  exact pairImage_sierpinskiRealColoring_of_preperfect r hr hYne hYp

/-- Sierpiński's coloring takes both colors on any uncountable set of reals. -/
theorem pairImage_sierpinskiRealColoring_of_uncountable (r : ℝ → ℝ → Prop)
    (hr : IsWellOrder ℝ r) {Y : Set ℝ} (hY : ¬ Y.Countable) :
    pairImage (sierpinskiRealColoring r hr) Y = Set.univ := by
  obtain ⟨Z, hZY, hZ⟩ := exists_homeomorph_rat_subset_of_uncountable_real hY
  have hsub : pairImage (sierpinskiRealColoring r hr) Z ⊆
      pairImage (sierpinskiRealColoring r hr) Y := by
    intro a ha
    obtain ⟨x, hx, y, hy, hne, rfl⟩ := (mem_pairImage_iff _ Z a).mp ha
    exact (mem_pairImage_iff _ Y _).mpr ⟨x, hZY hx, y, hZY hy, hne, rfl⟩
  rw [pairImage_sierpinskiRealColoring_of_homeomorph_rat r hr hZ] at hsub
  exact Set.univ_subset_iff.mp hsub

/-- Optimality of two colors in Theorem A and Corollary B: `sierpinskiRealColoring` takes strictly
more than one color on every subset homeomorphic to $\mathbb{Q}$. -/
theorem not_exists_monochromatic_sierpinskiReal (r : ℝ → ℝ → Prop) (hr : IsWellOrder ℝ r)
    {Y : Set ℝ} (hY : Nonempty (Y ≃ₜ ℚ)) :
    1 < (pairImage (sierpinskiRealColoring r hr) Y).encard := by
  rw [pairImage_sierpinskiRealColoring_of_homeomorph_rat r hr hY, Set.encard_univ]
  simp

/-- Optimality of two colors on uncountable sets of reals: `sierpinskiRealColoring` takes strictly
more than one color on every uncountable subset of $\mathbb{R}$. -/
theorem not_exists_monochromatic_sierpinskiReal_of_uncountable (r : ℝ → ℝ → Prop)
    (hr : IsWellOrder ℝ r) {Y : Set ℝ} (hY : ¬ Y.Countable) :
    1 < (pairImage (sierpinskiRealColoring r hr) Y).encard := by
  rw [pairImage_sierpinskiRealColoring_of_uncountable r hr hY, Set.encard_univ]
  simp

/-- **Sierpiński's pair coloring on $\mathbb{Q}$**: given a well-ordering `r` on $\mathbb{Q}$, for
$x < y$ this assigns `0` if `r x y` and `1` if `r y x`. -/
noncomputable def sierpinskiRatColoring (r : ℚ → ℚ → Prop) (_ : IsWellOrder ℚ r) :
    {s : Sym2 ℚ // ¬ s.IsDiag} → Fin 2 :=
  sierpinskiOrderColoring r

/-- Evaluation of `sierpinskiRatColoring` on an ordered pair `x < y`. -/
@[simp]
theorem sierpinskiRatColoring_apply (r : ℚ → ℚ → Prop) (hr : IsWellOrder ℚ r)
    {x y : ℚ} (hxy : x < y) (h : ¬ (s(x, y)).IsDiag) [Decidable (r x y)] :
    sierpinskiRatColoring r hr ⟨s(x, y), h⟩ = if r x y then 0 else 1 := by
  have h0 := sierpinskiOrderColoring_apply r hxy h
  change sierpinskiOrderColoring r ⟨s(x, y), h⟩ = if r x y then 0 else 1
  rw [h0]
  by_cases hrxy : r x y <;> simp [hrxy]

/-- If `x < y` and `r x y`, then `sierpinskiRatColoring` assigns color `0` to `{x, y}`. -/
theorem sierpinskiRatColoring_eq_zero_of_lt (r : ℚ → ℚ → Prop) (hr : IsWellOrder ℚ r)
    {x y : ℚ} (hxy : x < y) (hrxy : r x y) (h : ¬ (s(x, y)).IsDiag) :
    sierpinskiRatColoring r hr ⟨s(x, y), h⟩ = 0 := by
  classical
  rw [sierpinskiRatColoring_apply r hr hxy h, ite_eq_left_iff.mpr fun hc ↦ (hc hrxy).elim]

/-- If `x < y` and `r y x`, then `sierpinskiRatColoring` assigns color `1` to `{x, y}`. -/
theorem sierpinskiRatColoring_eq_one_of_lt (r : ℚ → ℚ → Prop) (hr : IsWellOrder ℚ r)
    {x y : ℚ} (hxy : x < y) (hryx : r y x) (h : ¬ (s(x, y)).IsDiag) :
    sierpinskiRatColoring r hr ⟨s(x, y), h⟩ = 1 := by
  classical
  let _ : IsWellOrder ℚ r := hr
  have hnot : ¬ r x y := fun hrxy ↦ (asymm_of r hrxy) hryx
  rw [sierpinskiRatColoring_apply r hr hxy h, ite_eq_right_iff.mpr fun hc ↦ (hnot hc).elim]

/-- `sierpinskiRatColoring` takes both colors on every subset of $\mathbb{Q}$ order-isomorphic to
$\mathbb{Z}$. -/
theorem pairImage_sierpinskiRatColoring_of_orderIso_int (r : ℚ → ℚ → Prop)
    (hr : IsWellOrder ℚ r) {Y : Set ℚ} (hY : Nonempty (Y ≃o ℤ)) :
    pairImage (sierpinskiRatColoring r hr) Y = Set.univ := by
  obtain ⟨e⟩ := hY
  exact pairImage_sierpinskiOrderColoring_of_strictMono_int r hr Y
    (fun n ↦ (e.symm n).1) (fun n ↦ (e.symm n).2)
    (fun _ _ hab ↦ e.symm.strictMono hab)

/-- `sierpinskiRatColoring` takes both colors on every subset of $\mathbb{Q}$ order-isomorphic to
$\mathbb{Q}$. -/
theorem pairImage_sierpinskiRatColoring_of_orderIso_rat (r : ℚ → ℚ → Prop)
    (hr : IsWellOrder ℚ r) {Y : Set ℚ} (hY : Nonempty (Y ≃o ℚ)) :
    pairImage (sierpinskiRatColoring r hr) Y = Set.univ := by
  obtain ⟨e⟩ := hY
  exact pairImage_sierpinskiOrderColoring_of_strictMono_int r hr Y
    (fun n ↦ (e.symm (n : ℚ)).1) (fun n ↦ (e.symm (n : ℚ)).2)
    (fun _ _ hab ↦ e.symm.strictMono (Int.cast_strictMono hab))

end Sierpinski1933

/-! ### Corollary C: Counterexample and Sharp 32-Relation Theorem -/

section CorollaryC

/-- The 20 binary relations on $\mathbb{R}$ listed in Corollary C (`arXiv:2405.18431`), built from
the usual order $<$ and a well-ordering `r`. -/
def corollaryCRelations (r : ℝ → ℝ → Prop) : List (ℝ → ℝ → Prop) :=
  [ ⊤
  , ⊥
  , (· = ·)
  , (· ≠ ·)
  , (· < ·)
  , (· > ·)
  , (· ≤ ·)
  , (· ≥ ·)
  , r
  , flip r
  , fun x y ↦ r x y ∨ x = y
  , fun x y ↦ r y x ∨ x = y
  , fun x y ↦ x < y ∧ r x y
  , fun x y ↦ x < y ∧ r y x
  , fun x y ↦ x > y ∧ r x y
  , fun x y ↦ x > y ∧ r y x
  , fun x y ↦ x ≤ y ∧ r x y
  , fun x y ↦ x ≤ y ∧ r y x
  , fun x y ↦ x ≥ y ∧ r x y
  , fun x y ↦ x ≥ y ∧ r y x ]

/-- Definitional unfolding of `corollaryCRelations`. -/
theorem corollaryCRelations_def (r : ℝ → ℝ → Prop) :
    corollaryCRelations r =
      [ ⊤
      , ⊥
      , (· = ·)
      , (· ≠ ·)
      , (· < ·)
      , (· > ·)
      , (· ≤ ·)
      , (· ≥ ·)
      , r
      , flip r
      , fun x y ↦ r x y ∨ x = y
      , fun x y ↦ r y x ∨ x = y
      , fun x y ↦ x < y ∧ r x y
      , fun x y ↦ x < y ∧ r y x
      , fun x y ↦ x > y ∧ r x y
      , fun x y ↦ x > y ∧ r y x
      , fun x y ↦ x ≤ y ∧ r x y
      , fun x y ↦ x ≤ y ∧ r y x
      , fun x y ↦ x ≥ y ∧ r x y
      , fun x y ↦ x ≥ y ∧ r y x ] := by
  rfl

/-- `corollaryCRelations r` contains exactly 20 relations. -/
theorem corollaryCRelations_length (r : ℝ → ℝ → Prop) :
    (corollaryCRelations r).length = 20 := by
  rfl

private lemma exists_lt_rel_and_gt_rel_of_homeomorph_rat (r : ℝ → ℝ → Prop)
    (hr : IsWellOrder ℝ r) {Y : Set ℝ} (hY : Nonempty (Y ≃ₜ ℚ)) :
    (∃ x₁ ∈ Y, ∃ y₁ ∈ Y, x₁ < y₁ ∧ r x₁ y₁) ∧
      (∃ x₂ ∈ Y, ∃ y₂ ∈ Y, x₂ < y₂ ∧ r y₂ x₂) := by
  classical
  let _ : IsWellOrder ℝ r := hr
  have himg := pairImage_sierpinskiRealColoring_of_homeomorph_rat r hr hY
  have h0 : (0 : Fin 2) ∈ pairImage (sierpinskiRealColoring r hr) Y := himg ▸ Set.mem_univ 0
  have h1 : (1 : Fin 2) ∈ pairImage (sierpinskiRealColoring r hr) Y := himg ▸ Set.mem_univ 1
  obtain ⟨a₁, ha₁, b₁, hb₁, hne₁, hc₀⟩ := (mem_pairImage_iff _ Y 0).mp h0
  obtain ⟨a₂, ha₂, b₂, hb₂, hne₂, hc₁⟩ := (mem_pairImage_iff _ Y 1).mp h1
  refine ⟨?_, ?_⟩
  · rcases lt_or_gt_of_ne hne₁ with hlt | hgt
    · rw [sierpinskiRealColoring_apply r hr hlt] at hc₀
      by_cases hr₁ : r a₁ b₁
      · exact ⟨a₁, ha₁, b₁, hb₁, hlt, hr₁⟩
      · simp [hr₁] at hc₀
    · have hsub : (⟨s(a₁, b₁), Sym2.mk_isDiag_iff.not.mpr hne₁⟩ : {s : Sym2 ℝ // ¬ s.IsDiag}) =
          ⟨s(b₁, a₁), Sym2.mk_isDiag_iff.not.mpr hgt.ne⟩ := Subtype.ext Sym2.eq_swap
      rw [hsub, sierpinskiRealColoring_apply r hr hgt] at hc₀
      by_cases hr₁ : r b₁ a₁
      · exact ⟨b₁, hb₁, a₁, ha₁, hgt, hr₁⟩
      · simp [hr₁] at hc₀
  · rcases lt_or_gt_of_ne hne₂ with hlt | hgt
    · rw [sierpinskiRealColoring_apply r hr hlt] at hc₁
      by_cases hr₂ : r a₂ b₂
      · simp [hr₂] at hc₁
      · have hryx : r b₂ a₂ := (trichotomous_of r a₂ b₂).resolve_left hr₂ |>.resolve_left hlt.ne
        exact ⟨a₂, ha₂, b₂, hb₂, hlt, hryx⟩
    · have hsub : (⟨s(a₂, b₂), Sym2.mk_isDiag_iff.not.mpr hne₂⟩ : {s : Sym2 ℝ // ¬ s.IsDiag}) =
          ⟨s(b₂, a₂), Sym2.mk_isDiag_iff.not.mpr hgt.ne⟩ := Subtype.ext Sym2.eq_swap
      rw [hsub, sierpinskiRealColoring_apply r hr hgt] at hc₁
      by_cases hr₂ : r b₂ a₂
      · simp [hr₂] at hc₁
      · have hryx : r a₂ b₂ := (trichotomous_of r b₂ a₂).resolve_left hr₂ |>.resolve_left hgt.ne
        exact ⟨b₂, hb₂, a₂, ha₂, hgt, hryx⟩

/-- Explicit symmetric Sierpiński counterexample relation on $\mathbb{R}$ ruling out all 20
relations of `corollaryCRelations` on every subset homeomorphic to $\mathbb{Q}$. -/
theorem corollaryC_counterexample_univ (r : ℝ → ℝ → Prop) (hr : IsWellOrder ℝ r)
    {Y : Set ℝ} (hY : Nonempty (Y ≃ₜ ℚ)) {R : ℝ → ℝ → Prop}
    (hR : R ∈ corollaryCRelations r) :
    ¬ (∀ x y : ℝ, x ∈ Y → y ∈ Y → (((x < y ∧ r x y) ∨ (y < x ∧ r y x)) ↔ R x y)) := by
  let _ : IsWellOrder ℝ r := hr
  obtain ⟨⟨x₁, hx₁, y₁, hy₁, hlt₁, hr₁⟩, ⟨x₂, hx₂, y₂, hy₂, hlt₂, hr₂⟩⟩ :=
    exists_lt_rel_and_gt_rel_of_homeomorph_rat r hr hY
  have hE₁ : (x₁ < y₁ ∧ r x₁ y₁) ∨ (y₁ < x₁ ∧ r y₁ x₁) := Or.inl ⟨hlt₁, hr₁⟩
  have hE₁' : (y₁ < x₁ ∧ r y₁ x₁) ∨ (x₁ < y₁ ∧ r x₁ y₁) := Or.inr ⟨hlt₁, hr₁⟩
  have hnot_r₁ : ¬ r y₁ x₁ := asymm_of r hr₁
  have hnot_r₂ : ¬ r x₂ y₂ := asymm_of r hr₂
  have hnot_E₂ : ¬ ((x₂ < y₂ ∧ r x₂ y₂) ∨ (y₂ < x₂ ∧ r y₂ x₂)) := by
    rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact hnot_r₂ h
    · exact hlt₂.not_gt h
  intro hall
  simp only [corollaryCRelations, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hnot_E₂ ((hall x₂ y₂ hx₂ hy₂).mpr trivial)
  · exact (hall x₁ y₁ hx₁ hy₁).mp hE₁
  · exact hlt₁.ne ((hall x₁ y₁ hx₁ hy₁).mp hE₁)
  · exact hnot_E₂ ((hall x₂ y₂ hx₂ hy₂).mpr hlt₂.ne)
  · exact hlt₁.not_gt ((hall y₁ x₁ hy₁ hx₁).mp hE₁')
  · exact hlt₁.not_gt ((hall x₁ y₁ hx₁ hy₁).mp hE₁)
  · exact hlt₁.not_ge ((hall y₁ x₁ hy₁ hx₁).mp hE₁')
  · exact hlt₁.not_ge ((hall x₁ y₁ hx₁ hy₁).mp hE₁)
  · exact hnot_r₁ ((hall y₁ x₁ hy₁ hx₁).mp hE₁')
  · exact hnot_r₁ ((hall x₁ y₁ hx₁ hy₁).mp hE₁)
  · rcases (hall y₁ x₁ hy₁ hx₁).mp hE₁' with h | h
    · exact hnot_r₁ h
    · exact hlt₁.ne h.symm
  · rcases (hall x₁ y₁ hx₁ hy₁).mp hE₁ with h | h
    · exact hnot_r₁ h
    · exact hlt₁.ne h
  · exact hlt₁.not_gt ((hall y₁ x₁ hy₁ hx₁).mp hE₁').1
  · exact hnot_r₁ ((hall x₁ y₁ hx₁ hy₁).mp hE₁).2
  · exact hlt₁.not_gt ((hall x₁ y₁ hx₁ hy₁).mp hE₁).1
  · exact hlt₁.not_gt ((hall x₁ y₁ hx₁ hy₁).mp hE₁).1
  · exact hlt₁.not_ge ((hall y₁ x₁ hy₁ hx₁).mp hE₁').1
  · exact hnot_r₁ ((hall x₁ y₁ hx₁ hy₁).mp hE₁).2
  · exact hlt₁.not_ge ((hall x₁ y₁ hx₁ hy₁).mp hE₁).1
  · exact hlt₁.not_ge ((hall x₁ y₁ hx₁ hy₁).mp hE₁).1

/-- **Counterexample to Corollary C**: for every well-order `r` on $\mathbb{R}$, taking
$X = \mathbb{R}$ and $E(x, y) \iff (x < y \land r\,x\,y) \lor (y < x \land r\,y\,x)$, no subset
$Y \subseteq X$ homeomorphic to $\mathbb{Q}$ has $E|_Y$ equal to any of the 20 relations in
`corollaryCRelations r`. -/
theorem corollaryC_counterexample (r : ℝ → ℝ → Prop) (hr : IsWellOrder ℝ r) :
    ∃ X : Set ℝ, ¬ X.Countable ∧ ∃ E : X → X → Prop,
      ∀ Y : Set ℝ, ∀ hYX : Y ⊆ X, Nonempty (Y ≃ₜ ℚ) →
        ∀ R ∈ corollaryCRelations r,
          ¬ (∀ x y : ℝ, ∀ hx : x ∈ Y, ∀ hy : y ∈ Y,
            E ⟨x, hYX hx⟩ ⟨y, hYX hy⟩ ↔ R x y) := by
  refine ⟨Set.univ, fun h ↦ not_countable (countable_univ_iff.mp h),
    fun x y ↦ (x.1 < y.1 ∧ r x.1 y.1) ∨ (y.1 < x.1 ∧ r y.1 x.1), ?_⟩
  intro Y _ hY R hR hall
  exact corollaryC_counterexample_univ r hr hY hR
    fun x y hx hy ↦ by simpa using hall x y hx hy

private def encodeTriple (b₁ b₂ b₃ : Bool) : Fin 8 :=
  ⟨(if b₁ then 4 else 0) + (if b₂ then 2 else 0) + (if b₃ then 1 else 0), by
    cases b₁ <;> cases b₂ <;> cases b₃ <;> decide⟩

private lemma encodeTriple_inj {a₁ a₂ a₃ b₁ b₂ b₃ : Bool}
    (h : encodeTriple a₁ a₂ a₃ = encodeTriple b₁ b₂ b₃) :
    a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ := by
  cases a₁ <;> cases a₂ <;> cases a₃ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;>
    simp_all [encodeTriple]

/-- **Sharp Repaired Corollary C (32 relations)**: for any uncountable $X \subseteq \mathbb{R}$,
any well-order `r` on $\mathbb{R}$, and any binary relation `E : X → X → Prop`, there exist
$Y \subseteq X$ homeomorphic to $\mathbb{Q}$ and five Booleans `(b_diag, a₀, b₀, a₁, b₁)`
specifying `E` on `Y` across the 5 orbit pieces `=`, `< ∩ r`, `> ∩ r⁻¹`, `< ∩ r⁻¹`, and
`> ∩ r`. -/
theorem corollaryC_repaired_32 {X : Set ℝ} (hX : ¬ X.Countable)
    (r : ℝ → ℝ → Prop) (hr : IsWellOrder ℝ r) (E : X → X → Prop) :
    ∃ (Y : Set ℝ) (hYX : Y ⊆ X), Nonempty (Y ≃ₜ ℚ) ∧
      ∃ b_diag a₀ b₀ a₁ b₁ : Bool,
        ∀ x, ∀ hx : x ∈ Y, ∀ y, ∀ hy : y ∈ Y,
          E ⟨x, hYX hx⟩ ⟨y, hYX hy⟩ ↔
            (x = y ∧ b_diag = true) ∨
            (x < y ∧ r x y ∧ a₀ = true) ∨
            (y < x ∧ r y x ∧ b₀ = true) ∨
            (x < y ∧ r y x ∧ a₁ = true) ∨
            (y < x ∧ r x y ∧ b₁ = true) := by
  classical
  let _ : IsWellOrder ℝ r := hr
  let XT : Set ℝ := {x : ℝ | ∃ hx : x ∈ X, E ⟨x, hx⟩ ⟨x, hx⟩}
  let XF : Set ℝ := {x : ℝ | ∃ hx : x ∈ X, ¬ E ⟨x, hx⟩ ⟨x, hx⟩}
  have hXcov : X ⊆ XT ∪ XF := fun x hx ↦ by
    by_cases hE : E ⟨x, hx⟩ ⟨x, hx⟩
    · exact Or.inl ⟨hx, hE⟩
    · exact Or.inr ⟨hx, hE⟩
  have hsplit : ∃ (X' : Set ℝ) (hX'X : X' ⊆ X) (b_diag : Bool), ¬ X'.Countable ∧
      ∀ x, ∀ hx : x ∈ X', E ⟨x, hX'X hx⟩ ⟨x, hX'X hx⟩ ↔ b_diag = true := by
    by_cases hXT : XT.Countable
    · have hXF : ¬ XF.Countable := fun h ↦ hX ((hXT.union h).mono hXcov)
      refine ⟨XF, fun _ hx ↦ hx.1, false, hXF, fun x hx ↦ ?_⟩
      simp only [Bool.false_eq_true, iff_false]
      exact hx.2
    · refine ⟨XT, fun _ hx ↦ hx.1, true, hXT, fun x hx ↦ ?_⟩
      simp only [iff_true]
      exact hx.2
  obtain ⟨X', hX'X, b_diag, hX'_unc, hdiag⟩ := hsplit
  let f : X' → X' → Fin 8 := fun x y ↦
    if x.1 < y.1 then
      encodeTriple (decide (r x.1 y.1))
        (decide (E ⟨x.1, hX'X x.2⟩ ⟨y.1, hX'X y.2⟩))
        (decide (E ⟨y.1, hX'X y.2⟩ ⟨x.1, hX'X x.2⟩))
    else if y.1 < x.1 then
      encodeTriple (decide (r y.1 x.1))
        (decide (E ⟨y.1, hX'X y.2⟩ ⟨x.1, hX'X x.2⟩))
        (decide (E ⟨x.1, hX'X x.2⟩ ⟨y.1, hX'X y.2⟩))
    else 0
  have hf_symm : ∀ x y : X', f x y = f y x := by
    intro x y
    rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
    · have hnot : ¬ y.1 < x.1 := hlt.not_gt
      simp only [f, hlt, hnot, ↓reduceIte]
    · have h1 : ¬ x.1 < y.1 := by rw [heq]; exact lt_irrefl _
      have h2 : ¬ y.1 < x.1 := by rw [heq]; exact lt_irrefl _
      simp only [f, h1, h2, ↓reduceIte]
    · have hnot : ¬ x.1 < y.1 := hgt.not_gt
      simp only [f, hgt, hnot, ↓reduceIte]
  let c : {s : Sym2 X' // ¬ s.IsDiag} → Fin 8 := fun s ↦ Sym2.lift ⟨f, hf_symm⟩ s.1
  obtain ⟨Y, hYX', hY, hcY⟩ := theoremA_reals_subset hX'_unc (by decide : 0 < 8) c
  have hYX : Y ⊆ X := hYX'.trans hX'X
  obtain ⟨⟨x₀, hx₀, y₀, hy₀, hlt₀, hr₀⟩, ⟨x₁, hx₁, y₁, hy₁, hlt₁, hr₁⟩⟩ :=
    exists_lt_rel_and_gt_rel_of_homeomorph_rat r hr hY
  let a₀ : Bool := decide (E ⟨x₀, hYX hx₀⟩ ⟨y₀, hYX hy₀⟩)
  let b₀ : Bool := decide (E ⟨y₀, hYX hy₀⟩ ⟨x₀, hYX hx₀⟩)
  let a₁ : Bool := decide (E ⟨x₁, hYX hx₁⟩ ⟨y₁, hYX hy₁⟩)
  let b₁ : Bool := decide (E ⟨y₁, hYX hy₁⟩ ⟨x₁, hYX hx₁⟩)
  let k₀ : Fin 8 := encodeTriple true a₀ b₀
  let k₁ : Fin 8 := encodeTriple false a₁ b₁
  have hk₀_mem : k₀ ∈ pairImage c (Subtype.val ⁻¹' Y) := by
    refine (mem_pairImage_iff c (Subtype.val ⁻¹' Y) k₀).mpr ?_
    refine ⟨⟨x₀, hYX' hx₀⟩, hx₀, ⟨y₀, hYX' hy₀⟩, hy₀,
      fun h ↦ hlt₀.ne (congrArg Subtype.val h), ?_⟩
    simp only [c, Sym2.lift_mk, f, hlt₀, ↓reduceIte, k₀, a₀, b₀]
    simp [hr₀]
  have hk₁_mem : k₁ ∈ pairImage c (Subtype.val ⁻¹' Y) := by
    refine (mem_pairImage_iff c (Subtype.val ⁻¹' Y) k₁).mpr ?_
    refine ⟨⟨x₁, hYX' hx₁⟩, hx₁, ⟨y₁, hYX' hy₁⟩, hy₁,
      fun h ↦ hlt₁.ne (congrArg Subtype.val h), ?_⟩
    have hnot₁ : ¬ r x₁ y₁ := asymm_of r hr₁
    simp only [c, Sym2.lift_mk, f, hlt₁, ↓reduceIte, k₁, a₁, b₁]
    simp [hnot₁]
  have hk_ne : k₀ ≠ k₁ := fun h ↦ by
    have h1 := (encodeTriple_inj h).1
    exact Bool.noConfusion h1
  have hmem_two : ∀ k ∈ pairImage c (Subtype.val ⁻¹' Y), k = k₀ ∨ k = k₁ := by
    intro k hk
    by_contra hnot
    push Not at hnot
    have hsub : ({k, k₀, k₁} : Set (Fin 8)) ⊆ pairImage c (Subtype.val ⁻¹' Y) := by
      intro z hz
      rcases hz with rfl | rfl | rfl
      · exact hk
      · exact hk₀_mem
      · exact hk₁_mem
    have hk_pair : k ∉ ({k₀, k₁} : Set (Fin 8)) := by
      simp only [mem_insert_iff, mem_singleton_iff, not_or]
      exact hnot
    have hk₀_sing : k₀ ∉ ({k₁} : Set (Fin 8)) := by
      simpa using hk_ne
    have hcard3 : ({k, k₀, k₁} : Set (Fin 8)).encard = 3 := by
      rw [Set.encard_insert_of_notMem hk_pair, Set.encard_insert_of_notMem hk₀_sing,
        Set.encard_singleton]
      rfl
    have hle : (3 : ℕ∞) ≤ 2 := hcard3 ▸ (Set.encard_le_encard hsub).trans hcY
    exact (by decide : ¬ (3 : ℕ∞) ≤ 2) hle
  refine ⟨Y, hYX, hY, b_diag, a₀, b₀, a₁, b₁, fun x hx y hy ↦ ?_⟩
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have hmem : f ⟨x, hYX' hx⟩ ⟨y, hYX' hy⟩ ∈ pairImage c (Subtype.val ⁻¹' Y) := by
      refine (mem_pairImage_iff c (Subtype.val ⁻¹' Y) _).mpr ?_
      exact ⟨⟨x, hYX' hx⟩, hx, ⟨y, hYX' hy⟩, hy, fun h ↦ hlt.ne (congrArg Subtype.val h), rfl⟩
    have hval : f ⟨x, hYX' hx⟩ ⟨y, hYX' hy⟩ =
        encodeTriple (decide (r x y))
          (decide (E ⟨x, hYX hx⟩ ⟨y, hYX hy⟩))
          (decide (E ⟨y, hYX hy⟩ ⟨x, hYX hx⟩)) := by
      simp [f, hlt]
    by_cases hrxy : r x y
    · have hnot_ryx : ¬ r y x := asymm_of r hrxy
      have hnot_eq : f ⟨x, hYX' hx⟩ ⟨y, hYX' hy⟩ ≠ k₁ := by
        intro heq
        rw [hval] at heq
        have h1 := (encodeTriple_inj heq).1
        simp [hrxy] at h1
      have heq0 : f ⟨x, hYX' hx⟩ ⟨y, hYX' hy⟩ = k₀ :=
        (hmem_two _ hmem).resolve_right hnot_eq
      rw [hval] at heq0
      have ha : decide (E ⟨x, hYX hx⟩ ⟨y, hYX hy⟩) = a₀ := (encodeTriple_inj heq0).2.1
      have hE_iff : E ⟨x, hYX hx⟩ ⟨y, hYX hy⟩ ↔ a₀ = true := by
        rw [← ha, decide_eq_true_eq]
      have hnot_lt : ¬ y < x := hlt.not_gt
      simp [hE_iff, hlt, hlt.ne, hrxy, hnot_ryx, hnot_lt]
    · have hryx : r y x := (trichotomous_of r x y).resolve_left hrxy |>.resolve_left hlt.ne
      have hnot_eq : f ⟨x, hYX' hx⟩ ⟨y, hYX' hy⟩ ≠ k₀ := by
        intro heq
        rw [hval] at heq
        have h1 := (encodeTriple_inj heq).1
        simp [hrxy] at h1
      have heq1 : f ⟨x, hYX' hx⟩ ⟨y, hYX' hy⟩ = k₁ :=
        (hmem_two _ hmem).resolve_left hnot_eq
      rw [hval] at heq1
      have ha : decide (E ⟨x, hYX hx⟩ ⟨y, hYX hy⟩) = a₁ := (encodeTriple_inj heq1).2.1
      have hE_iff : E ⟨x, hYX hx⟩ ⟨y, hYX hy⟩ ↔ a₁ = true := by
        rw [← ha, decide_eq_true_eq]
      have hnot_lt : ¬ y < x := hlt.not_gt
      simp [hE_iff, hlt, hlt.ne, hrxy, hryx, hnot_lt]
  · simp [hdiag x (hYX' hx)]
  · have hmem : f ⟨y, hYX' hy⟩ ⟨x, hYX' hx⟩ ∈ pairImage c (Subtype.val ⁻¹' Y) := by
      refine (mem_pairImage_iff c (Subtype.val ⁻¹' Y) _).mpr ?_
      exact ⟨⟨y, hYX' hy⟩, hy, ⟨x, hYX' hx⟩, hx, fun h ↦ hgt.ne (congrArg Subtype.val h), rfl⟩
    have hval : f ⟨y, hYX' hy⟩ ⟨x, hYX' hx⟩ =
        encodeTriple (decide (r y x))
          (decide (E ⟨y, hYX hy⟩ ⟨x, hYX hx⟩))
          (decide (E ⟨x, hYX hx⟩ ⟨y, hYX hy⟩)) := by
      simp [f, hgt]
    by_cases hryx : r y x
    · have hnot_rxy : ¬ r x y := asymm_of r hryx
      have hnot_eq : f ⟨y, hYX' hy⟩ ⟨x, hYX' hx⟩ ≠ k₁ := by
        intro heq
        rw [hval] at heq
        have h1 := (encodeTriple_inj heq).1
        simp [hryx] at h1
      have heq0 : f ⟨y, hYX' hy⟩ ⟨x, hYX' hx⟩ = k₀ :=
        (hmem_two _ hmem).resolve_right hnot_eq
      rw [hval] at heq0
      have hb : decide (E ⟨x, hYX hx⟩ ⟨y, hYX hy⟩) = b₀ := (encodeTriple_inj heq0).2.2
      have hE_iff : E ⟨x, hYX hx⟩ ⟨y, hYX hy⟩ ↔ b₀ = true := by
        rw [← hb, decide_eq_true_eq]
      have hnot_lt : ¬ x < y := hgt.not_gt
      simp [hE_iff, hgt, hgt.ne.symm, hryx, hnot_rxy, hnot_lt]
    · have hrxy : r x y := (trichotomous_of r y x).resolve_left hryx |>.resolve_left hgt.ne
      have hnot_eq : f ⟨y, hYX' hy⟩ ⟨x, hYX' hx⟩ ≠ k₀ := by
        intro heq
        rw [hval] at heq
        have h1 := (encodeTriple_inj heq).1
        simp [hryx] at h1
      have heq1 : f ⟨y, hYX' hy⟩ ⟨x, hYX' hx⟩ = k₁ :=
        (hmem_two _ hmem).resolve_left hnot_eq
      rw [hval] at heq1
      have hb : decide (E ⟨x, hYX hx⟩ ⟨y, hYX hy⟩) = b₁ := (encodeTriple_inj heq1).2.2
      have hE_iff : E ⟨x, hYX hx⟩ ⟨y, hYX hy⟩ ↔ b₁ = true := by
        rw [← hb, decide_eq_true_eq]
      have hnot_lt : ¬ x < y := hgt.not_gt
      simp [hE_iff, hgt, hgt.ne.symm, hryx, hrxy, hnot_lt]

/-- Explicit non-vacuity witness for `corollaryC_counterexample` instantiated at Lean's canonical
well-ordering `WellOrderingRel` on $\mathbb{R}$. -/
theorem corollaryC_counterexample_default :
    ∃ X : Set ℝ, ¬ X.Countable ∧ ∃ E : X → X → Prop,
      ∀ Y : Set ℝ, ∀ hYX : Y ⊆ X, Nonempty (Y ≃ₜ ℚ) →
        ∀ R ∈ corollaryCRelations WellOrderingRel,
          ¬ (∀ x y : ℝ, ∀ hx : x ∈ Y, ∀ hy : y ∈ Y,
            E ⟨x, hYX hx⟩ ⟨y, hYX hy⟩ ↔ R x y) :=
  corollaryC_counterexample WellOrderingRel WellOrderingRel.isWellOrder

/-- **Sharpness of the 32-relation classification**: for every uncountable $X \subseteq \mathbb{R}$,
every well-ordering `r` on $\mathbb{R}$, and each of the $2^5 = 32$ Boolean combinations
`(b_diag, a₀, b₀, a₁, b₁)`, the corresponding canonical relation `E` on $X$ admits subsets
$Y \subseteq X$ homeomorphic to $\mathbb{Q}$, and on every such copy `E` uniquely determines all
five Booleans, so no proper subset of the 32 relations suffices. -/
theorem corollaryC_repaired_32_sharp {X : Set ℝ} (hX : ¬ X.Countable)
    (r : ℝ → ℝ → Prop) (hr : IsWellOrder ℝ r) (b_diag a₀ b₀ a₁ b₁ : Bool) :
    ∃ E : X → X → Prop,
      (∃ Y ⊆ X, Nonempty (Y ≃ₜ ℚ)) ∧
      ∀ (Y : Set ℝ) (hYX : Y ⊆ X), Nonempty (Y ≃ₜ ℚ) →
        ∀ b_diag' a₀' b₀' a₁' b₁' : Bool,
          (∀ x, ∀ hx : x ∈ Y, ∀ y, ∀ hy : y ∈ Y,
            E ⟨x, hYX hx⟩ ⟨y, hYX hy⟩ ↔
              (x = y ∧ b_diag' = true) ∨
              (x < y ∧ r x y ∧ a₀' = true) ∨
              (y < x ∧ r y x ∧ b₀' = true) ∨
              (x < y ∧ r y x ∧ a₁' = true) ∨
              (y < x ∧ r x y ∧ b₁' = true)) →
          (b_diag', a₀', b₀', a₁', b₁') = (b_diag, a₀, b₀, a₁, b₁) := by
  let _ : IsWellOrder ℝ r := hr
  let E : X → X → Prop := fun x y ↦
    (x.1 = y.1 ∧ b_diag = true) ∨
    (x.1 < y.1 ∧ r x.1 y.1 ∧ a₀ = true) ∨
    (y.1 < x.1 ∧ r y.1 x.1 ∧ b₀ = true) ∨
    (x.1 < y.1 ∧ r y.1 x.1 ∧ a₁ = true) ∨
    (y.1 < x.1 ∧ r x.1 y.1 ∧ b₁ = true)
  refine ⟨E, exists_homeomorph_rat_subset_of_uncountable_real hX,
    fun Y hYX hY b_diag' a₀' b₀' a₁' b₁' hiff ↦ ?_⟩
  obtain ⟨e⟩ := hY
  have hx₀ : (e.symm 0).1 ∈ Y := (e.symm 0).2
  have hdiag := hiff (e.symm 0).1 hx₀ (e.symm 0).1 hx₀
  simp only [E, lt_irrefl, false_and, or_false, true_and] at hdiag
  have hb_diag : b_diag' = b_diag := Bool.eq_iff_iff.mpr hdiag.symm
  obtain ⟨⟨x₁, hx₁, y₁, hy₁, hlt₁, hr₁⟩, ⟨x₂, hx₂, y₂, hy₂, hlt₂, hr₂⟩⟩ :=
    exists_lt_rel_and_gt_rel_of_homeomorph_rat r hr ⟨e⟩
  have hnot_r₁ : ¬ r y₁ x₁ := asymm_of r hr₁
  have hnot_r₂ : ¬ r x₂ y₂ := asymm_of r hr₂
  have h1 := hiff x₁ hx₁ y₁ hy₁
  simp only [E, hlt₁, hlt₁.ne, hlt₁.not_gt, hr₁, hnot_r₁,
    true_and, false_and, false_or, or_false] at h1
  have ha₀ : a₀' = a₀ := Bool.eq_iff_iff.mpr h1.symm
  have h2 := hiff y₁ hy₁ x₁ hx₁
  simp only [E, hlt₁, hlt₁.ne.symm, hlt₁.not_gt, hr₁, hnot_r₁,
    true_and, false_and, false_or, or_false] at h2
  have hb₀ : b₀' = b₀ := Bool.eq_iff_iff.mpr h2.symm
  have h3 := hiff x₂ hx₂ y₂ hy₂
  simp only [E, hlt₂, hlt₂.ne, hlt₂.not_gt, hr₂, hnot_r₂,
    true_and, false_and, false_or, or_false] at h3
  have ha₁ : a₁' = a₁ := Bool.eq_iff_iff.mpr h3.symm
  have h4 := hiff y₂ hy₂ x₂ hx₂
  simp only [E, hlt₂, hlt₂.ne.symm, hlt₂.not_gt, hr₂, hnot_r₂,
    true_and, false_and, false_or] at h4
  have hb₁ : b₁' = b₁ := Bool.eq_iff_iff.mpr h4.symm
  simp [hb_diag, ha₀, hb₀, ha₁, hb₁]

end CorollaryC

/-! ### Corollary E: Non-σ-Discrete Metric Spaces -/

section CorollaryE

/-- **Corollary E**: every metric space $X$ that is not $\sigma$-discrete satisfies the partition
relation $X \to (\mathrm{top}\,\mathbb{Q})^2_{K, 2}$: for every positive integer $K$ and every
pair coloring $c : [X]^2 \to \mathrm{Fin}\,K$, there exists $Y \subseteq X$ homeomorphic to
$\mathbb{Q}$ on which $c$ takes at most $2$ colors. -/
theorem corollaryE_metric {X : Type u} [MetricSpace X]
    (hnsd : ¬ IsSigmaDiscreteSubspace (Set.univ : Set X))
    {K : ℕ} (hK : 0 < K) (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K) :
    ∃ Y : Set X, Nonempty (Y ≃ₜ ℚ) ∧ (pairImage c Y).encard ≤ 2 :=
  exists_homeomorph_rat_encard_le_two_of_regular_not_isLeftSeparated
    (fun hsep ↦ hnsd ((isLeftSeparated_iff_isSigmaDiscreteSubspace X).mp hsep))
    (MetricSpace.hasPointCountableBasis X) hK c

/-- Non-vacuity witness for `corollaryE_metric`: $\mathbb{R}$ is not $\sigma$-discrete. -/
theorem not_isSigmaDiscreteSubspace_real : ¬ IsSigmaDiscreteSubspace (Set.univ : Set ℝ) :=
  fun h ↦ not_countable
    (((isLeftSeparated_iff_isSigmaDiscreteSubspace ℝ).mpr h).countable_of_secondCountable ℝ)

end CorollaryE

end Papers.arxiv_2405_18431
