module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Corbo Esposito, Rosa Fera,
   Francesco Romeo, "OliVier: an Oil and Vinegar based cryptosystem", arXiv:2405.08375v1,
   https://arxiv.org/abs/2405.08375v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_08375/README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2405_08375.Defs
public import Papers.arxiv_2405_08375.HilbertSeries

/-!
# Oil-Variable Monomial Partition and Unconditional Properties of First Fall Degree

This module formalizes the Oil-variable monomial partition and general properties of
`firstFallDegree` in Section 3 of Corbo Esposito, Fera, and Romeo (`arXiv:2405.08375v1`):
- Oil-variable partition of squarefree monomials `𝓜^i_d` (`monomialSetExactOil`) and cumulative
  sets `𝓝^i_d = ⋃_{j=0}^i 𝓜^j_d` (`monomialSetUpToOil`), exact cardinalities `η^k_h` (`etaCount`),
  and graded subspaces `oilExactSubmodule` and `oilUpToSubmodule` in `S₂`.
- Oil-and-Vinegar multiplication containment `𝓜^i_{d-2} · 𝓝^1_2 ⊆ Span(𝓜^i_d ∪ 𝓜^{i+1}_d)` and
  `𝓝^i_{d-2} · 𝓝^1_2 ⊆ Span(𝓝^{i+1}_d)`.
- Unconditional finiteness and bounds `2 ≤ firstFallDegree f ≤ n + 2`, monotonicity
  `firstFallDegree (Fin.append f q) ≤ firstFallDegree f`, and an explicit strict inequality witness
  `firstFallDegree (Fin.append f q) < firstFallDegree f`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_08375

open MvPolynomial

/-! ### Oil-variable partition of squarefree monomials (`main.tex:473-487`) -/

section OilPartition

/-- Number of oil variables (`j ≥ v`) in a squarefree monomial support `s ⊆ Fin n`. -/
def oilCount {n : ℕ} (v : ℕ) (s : Finset (Fin n)) : ℕ :=
  (s.filter fun j : Fin n ↦ v ≤ j.1).card

/-- Number of vinegar variables (`j < v`) in a squarefree monomial support `s ⊆ Fin n`. -/
def vinegarCount {n : ℕ} (v : ℕ) (s : Finset (Fin n)) : ℕ :=
  (s.filter fun j : Fin n ↦ j.1 < v).card

lemma vinegarCount_add_oilCount {n : ℕ} (v : ℕ) (s : Finset (Fin n)) :
    vinegarCount v s + oilCount v s = s.card := by
  unfold vinegarCount oilCount
  have hdisj : Disjoint (s.filter fun j : Fin n ↦ j.1 < v)
      (s.filter fun j : Fin n ↦ v ≤ j.1) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have h1 := (Finset.mem_filter.mp hj1).2
    have h2 := (Finset.mem_filter.mp hj2).2
    omega
  have hunion : (s.filter fun j : Fin n ↦ j.1 < v) ∪ (s.filter fun j : Fin n ↦ v ≤ j.1) = s := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hj ↦ if hlt : j.1 < v then Or.inl ⟨hj, hlt⟩ else Or.inr ⟨hj, le_of_not_gt hlt⟩⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

lemma oilCount_le_card {n : ℕ} (v : ℕ) (s : Finset (Fin n)) :
    oilCount v s ≤ s.card := by
  have h := vinegarCount_add_oilCount v s
  omega

lemma oilCount_union_of_disjoint {n : ℕ} (v : ℕ) {s t : Finset (Fin n)} (hst : Disjoint s t) :
    oilCount v (s ∪ t) = oilCount v s + oilCount v t := by
  unfold oilCount
  rw [Finset.filter_union]
  exact Finset.card_union_of_disjoint (hst.mono (Finset.filter_subset _ s)
    (Finset.filter_subset _ t))

lemma oilDegree_sqfreeExponent {n : ℕ} (v : ℕ) (s : Finset (Fin n)) :
    oilDegree v (sqfreeExponent s) = oilCount v s := by
  rw [oilDegree_def]
  unfold oilCount
  have hfilter : (Finset.univ.filter fun j : Fin n ↦ v ≤ j.1).sum (fun j ↦ sqfreeExponent s j) =
      (s.filter fun j : Fin n ↦ v ≤ j.1).sum (fun _ ↦ (1 : ℕ)) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    symm
    rw [Finset.sum_congr rfl (fun j (hj : j ∈ s) ↦ by simp [sqfreeExponent_apply, hj] :
      ∀ j ∈ s, (if v ≤ j.1 then (1 : ℕ) else 0) = if v ≤ j.1 then sqfreeExponent s j else 0)]
    exact Finset.sum_subset (Finset.subset_univ s) fun j _ hjs ↦ by simp [sqfreeExponent_apply, hjs]
  rw [hfilter, Finset.sum_const, smul_eq_mul, mul_one]

/-- The set `𝓜^i_d` of squarefree monomials of degree `d` having `i` oil variables
(`main.tex:475-477`). -/
def monomialSetExactOil (n v d i : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Finset (Fin n))).filter fun s ↦ s.card = d ∧ oilCount v s = i

/-- The cumulative set `𝓝^i_d` of squarefree monomials of degree `d` having at most `i` oil
variables (`main.tex:479`). -/
def monomialSetUpToOil (n v d i : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Finset (Fin n))).filter fun s ↦ s.card = d ∧ oilCount v s ≤ i

@[simp]
lemma mem_monomialSetExactOil {n v d i : ℕ} {s : Finset (Fin n)} :
    s ∈ monomialSetExactOil n v d i ↔ s.card = d ∧ oilCount v s = i := by
  simp [monomialSetExactOil]

@[simp]
lemma mem_monomialSetUpToOil {n v d i : ℕ} {s : Finset (Fin n)} :
    s ∈ monomialSetUpToOil n v d i ↔ s.card = d ∧ oilCount v s ≤ i := by
  simp [monomialSetUpToOil]

lemma monomialSetExactOil_eq_empty_of_gt {n v d i : ℕ} (hdi : d < i) :
    monomialSetExactOil n v d i = ∅ := by
  ext s
  simp only [mem_monomialSetExactOil, Finset.notMem_empty, iff_false]
  rintro ⟨hcard, hoil⟩
  have hle := oilCount_le_card v s
  omega

lemma monomialSetExactOil_disjoint {n v d i j : ℕ} (hij : i ≠ j) :
    Disjoint (monomialSetExactOil n v d i) (monomialSetExactOil n v d j) := by
  rw [Finset.disjoint_left]
  intro s hsi hsj
  exact hij ((mem_monomialSetExactOil.mp hsi).2.symm.trans (mem_monomialSetExactOil.mp hsj).2)

/-- Cumulative decomposition `𝓝^i_d = ⋃_{j=0}^i 𝓜^j_d` (`main.tex:479`). -/
theorem monomialSetUpToOil_eq_biUnion (n v d i : ℕ) :
    (Finset.range (i + 1)).biUnion (monomialSetExactOil n v d) = monomialSetUpToOil n v d i := by
  ext s
  simp only [Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff, mem_monomialSetExactOil,
    mem_monomialSetUpToOil]
  exact ⟨fun ⟨j, hji, hd, ho⟩ ↦ ⟨hd, ho ▸ hji⟩, fun ⟨hd, ho⟩ ↦ ⟨oilCount v s, ho, hd, rfl⟩⟩

/-- Degree-`d` monomial partition `⋃_{i=0}^d 𝓜^i_d = { s | |s| = d }` (`main.tex:475`). -/
theorem biUnion_monomialSetExactOil_eq_deg (n v d : ℕ) :
    (Finset.range (d + 1)).biUnion (monomialSetExactOil n v d) =
      (Finset.univ : Finset (Finset (Fin n))).filter (fun s ↦ s.card = d) := by
  rw [monomialSetUpToOil_eq_biUnion]
  ext s
  simp only [mem_monomialSetUpToOil, Finset.mem_filter, Finset.mem_univ, true_and,
    and_iff_left_iff_imp]
  intro hd
  exact hd ▸ oilCount_le_card v s

/-- Exact cardinality `|𝓜^i_d| = binom(v, d - i) * binom(n - v, i)` when `i ≤ d` and `v ≤ n`. -/
theorem card_monomialSetExactOil {n v : ℕ} (hv : v ≤ n) {d i : ℕ} (hi : i ≤ d) :
    (monomialSetExactOil n v d i).card = v.choose (d - i) * (n - v).choose i := by
  set V : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ x.1 < v
  set O : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ v ≤ x.1
  have hV_card : V.card = v := by
    let eV : Fin v ≃ { x : Fin n // x ∈ V } :=
      { toFun := fun j ↦ ⟨Fin.castLE hv j, by simp [V]⟩
        invFun := fun x ↦ ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_coe, ← Fintype.card_congr eV, Fintype.card_fin]
  have hO_card : O.card = n - v := by
    let eO : Fin (n - v) ≃ { x : Fin n // x ∈ O } :=
      { toFun := fun r ↦ ⟨⟨v + r.1, by omega⟩, by simp [O]⟩
        invFun := fun x ↦ ⟨x.1.1 - v, by have := (Finset.mem_filter.mp x.2).2; omega⟩
        left_inv := fun r ↦ by ext; simp
        right_inv := fun x ↦ by ext; have := (Finset.mem_filter.mp x.2).2; simp; omega }
    rw [← Fintype.card_coe, ← Fintype.card_congr eO, Fintype.card_fin]
  have hVO_disj : Disjoint V O := Finset.disjoint_left.mpr fun x hxV hxO ↦ by
    have h1 := (Finset.mem_filter.mp hxV).2; have h2 := (Finset.mem_filter.mp hxO).2; omega
  have hbij : (monomialSetExactOil n v d i).card =
      (V.powersetCard (d - i) ×ˢ O.powersetCard i).card := by
    symm; refine Finset.card_bij (fun p _ ↦ p.1 ∪ p.2) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rcases Finset.mem_powersetCard.mp hp1 with ⟨hsub1, hcard1⟩
      rcases Finset.mem_powersetCard.mp hp2 with ⟨hsub2, hcard2⟩
      have hdisj : Disjoint p.1 p.2 := hVO_disj.mono hsub1 hsub2
      rw [mem_monomialSetExactOil]; refine ⟨?_, ?_⟩
      · rw [Finset.card_union_of_disjoint hdisj, hcard1, hcard2]; omega
      · rw [oilCount_union_of_disjoint v hdisj]
        have ho1 : oilCount v p.1 = 0 := by
          unfold oilCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro x hx; have := (Finset.mem_filter.mp (hsub1 hx)).2; omega
        have ho2 : oilCount v p.2 = i := by
          unfold oilCount
          have hfilt : (p.2.filter fun j : Fin n ↦ v ≤ j.1) = p.2 :=
            Finset.filter_eq_self.mpr fun x hx ↦ (Finset.mem_filter.mp (hsub2 hx)).2
          rw [hfilt, hcard2]
        rw [ho1, ho2, zero_add]
    · intro p hp q hq heq
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
      have hp1_sub := (Finset.mem_powersetCard.mp hp1).1
      have hp2_sub := (Finset.mem_powersetCard.mp hp2).1
      have hq1_sub := (Finset.mem_powersetCard.mp hq1).1
      have hq2_sub := (Finset.mem_powersetCard.mp hq2).1
      have hfst : ∀ A B : Finset (Fin n), A ⊆ V → B ⊆ O →
          ((A ∪ B).filter fun x : Fin n ↦ x.1 < v) = A := by
        intro A B hAV hBO
        ext x
        simp only [Finset.mem_filter, Finset.mem_union]
        refine ⟨fun ⟨hx, hlt⟩ ↦ hx.resolve_right fun hxB ↦
          not_le_of_gt hlt (Finset.mem_filter.mp (hBO hxB)).2,
          fun hxA ↦ ⟨Or.inl hxA, (Finset.mem_filter.mp (hAV hxA)).2⟩⟩
      have hsnd : ∀ A B : Finset (Fin n), A ⊆ V → B ⊆ O →
          ((A ∪ B).filter fun x : Fin n ↦ v ≤ x.1) = B := fun A B hAV hBO ↦ by
        ext x; simp only [Finset.mem_filter, Finset.mem_union]
        exact ⟨fun ⟨hx, hle⟩ ↦ hx.resolve_left fun hxA ↦
          not_lt_of_ge hle (Finset.mem_filter.mp (hAV hxA)).2,
          fun hxB ↦ ⟨Or.inr hxB, (Finset.mem_filter.mp (hBO hxB)).2⟩⟩
      refine Prod.ext ?_ ?_
      · rw [← hfst p.1 p.2 hp1_sub hp2_sub, heq, hfst q.1 q.2 hq1_sub hq2_sub]
      · rw [← hsnd p.1 p.2 hp1_sub hp2_sub, heq, hsnd q.1 q.2 hq1_sub hq2_sub]
    · intro s hs
      rcases mem_monomialSetExactOil.mp hs with ⟨hscard, hsoil⟩
      let sV := s.filter fun x : Fin n ↦ x.1 < v; let sO := s.filter fun x : Fin n ↦ v ≤ x.1
      refine ⟨(sV, sO), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [Finset.mem_powersetCard]
        refine ⟨fun x hx ↦ by simp [V, (Finset.mem_filter.mp hx).2], ?_⟩
        have hsum := vinegarCount_add_oilCount v s; change vinegarCount v s = d - i; omega
      · exact Finset.mem_powersetCard.mpr ⟨fun x hx ↦ by simp [O, (Finset.mem_filter.mp hx).2],
          hsoil⟩
      · ext x; simp only [sV, sO, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h ↦ h.elim And.left And.left,
          fun hx ↦ if hlt : x.1 < v then Or.inl ⟨hx, hlt⟩ else Or.inr ⟨hx, le_of_not_gt hlt⟩⟩
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hV_card,
    hO_card]

/-- Combinatorial count `η^k_h = |𝓝^k_h| = ∑_{j=0}^{min(h, k)} binom(v, h - j) binom(n - v, j)`
(`main.tex:487`). -/
def etaCount (n v h k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (min h k + 1), v.choose (h - j) * (n - v).choose j

lemma etaCount_def (n v h k : ℕ) :
    etaCount n v h k = ∑ j ∈ Finset.range (min h k + 1), v.choose (h - j) * (n - v).choose j := by
  rfl

/-- Exact identity `|𝓝^k_h| = etaCount n v h k` for all `v ≤ n` and `h, k ∈ ℕ` (`main.tex:487`). -/
theorem card_monomialSetUpToOil {n v : ℕ} (hv : v ≤ n) (h k : ℕ) :
    (monomialSetUpToOil n v h k).card = etaCount n v h k := by
  rw [← monomialSetUpToOil_eq_biUnion]
  have htrim : (Finset.range (k + 1)).biUnion (monomialSetExactOil n v h) =
      (Finset.range (min h k + 1)).biUnion (monomialSetExactOil n v h) := by
    ext s; simp only [Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff]
    refine ⟨fun ⟨j, hjk, hs⟩ ↦ ?_, fun ⟨j, hj, hs⟩ ↦ ⟨j, le_trans hj (min_le_right h k), hs⟩⟩
    rcases mem_monomialSetExactOil.mp hs with ⟨hc, ho⟩
    have := oilCount_le_card v s; exact ⟨j, le_min (by omega) hjk, hs⟩
  rw [htrim, Finset.card_biUnion]
  · unfold etaCount
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjh : j ≤ h := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) (min_le_left h k)
    exact card_monomialSetExactOil hv hjh
  · intro i _ j _ hij
    exact monomialSetExactOil_disjoint hij

/-- Subspace `Span_F(𝓜^i_d) ⊆ (S₂)_d` spanned by degree-`d` squarefree monomials with `i` oil
variables. -/
def oilExactSubmodule (F : Type*) [CommRing F] (n v d i : ℕ) :
    Submodule F (GradedFieldQuotient F 2 n) :=
  Submodule.span F ((sqfreeMonomial F) '' (monomialSetExactOil n v d i : Set (Finset (Fin n))))

/-- Subspace `Span_F(𝓝^i_d) ⊆ (S₂)_d` spanned by degree-`d` squarefree monomials with at most `i`
oil variables. -/
def oilUpToSubmodule (F : Type*) [CommRing F] (n v d i : ℕ) :
    Submodule F (GradedFieldQuotient F 2 n) :=
  Submodule.span F ((sqfreeMonomial F) '' (monomialSetUpToOil n v d i : Set (Finset (Fin n))))

lemma oilExactSubmodule_le_gradedComponent (F : Type*) [CommRing F] (n v d i : ℕ) :
    oilExactSubmodule F n v d i ≤ gradedComponent F 2 n d := by
  apply Submodule.span_le.mpr
  rintro _ ⟨s, hs, rfl⟩
  have hcard : s.card = d := (mem_monomialSetExactOil.mp hs).1
  simpa [hcard] using sqfreeMonomial_mem_gradedComponent F s

lemma oilUpToSubmodule_le_gradedComponent (F : Type*) [CommRing F] (n v d i : ℕ) :
    oilUpToSubmodule F n v d i ≤ gradedComponent F 2 n d := by
  apply Submodule.span_le.mpr
  rintro _ ⟨s, hs, rfl⟩
  have hcard : s.card = d := (mem_monomialSetUpToOil.mp hs).1
  simpa [hcard] using sqfreeMonomial_mem_gradedComponent F s

/-- Coordinate characterization of `oilUpToSubmodule F n v d i` inside `(S₂)_d`. -/
theorem mem_oilUpToSubmodule_iff (F : Type*) [CommRing F] {n v d i : ℕ}
    {x : GradedFieldQuotient F 2 n} :
    x ∈ oilUpToSubmodule F n v d i ↔
      x ∈ gradedComponent F 2 n d ∧
        ∀ s : Finset (Fin n), s.card = d → i < oilCount v s → sqfreeEquiv F n x s = 0 := by
  constructor
  · intro hx
    refine ⟨oilUpToSubmodule_le_gradedComponent F n v d i hx, ?_⟩
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb s hs ho ↦ by
        rw [map_add, Pi.add_apply, ha s hs ho, hb s hs ho, add_zero])
      (fun c a _ ha s hs ho ↦ by
        rw [map_smul, Pi.smul_apply, ha s hs ho, smul_zero]) hx
    rintro _ ⟨t, ht, rfl⟩ s _ ho
    rcases mem_monomialSetUpToOil.mp ht with ⟨_, hto⟩
    have hne : t ≠ s := fun h ↦ not_lt_of_ge (h ▸ hto) ho
    simp [sqfreeEquiv_apply, sqfreeCoordLinear_sqfreeMonomial, hne]
  · rintro ⟨hxdeg, hvan⟩
    have hrepr : x = ∑ s : Finset (Fin n), sqfreeEquiv F n x s • sqfreeMonomial F s := by
      rw [← sqfreeEquiv_symm_apply]
      exact ((sqfreeEquiv F n).symm_apply_apply x).symm
    rw [hrepr]
    refine Submodule.sum_mem _ fun s _ ↦ ?_
    by_cases hsd : s.card = d
    · by_cases hso : oilCount v s ≤ i
      · exact Submodule.smul_mem _ _
          (Submodule.subset_span ⟨s, mem_monomialSetUpToOil.mpr ⟨hsd, hso⟩, rfl⟩)
      · rw [hvan s hsd (Nat.lt_of_not_ge hso), zero_smul]
        exact Submodule.zero_mem _
    · have h0 := (mem_gradedComponent_two_iff F).mp hxdeg s hsd
      rw [sqfreeEquiv_apply, h0, zero_smul]
      exact Submodule.zero_mem _

/-- Coordinate equivalence `oilUpToSubmodule F n v d i ≃ₗ[F] (𝓝^i_d → F)`. -/
def oilUpToSubmoduleEquiv (F : Type*) [CommRing F] (n v d i : ℕ) :
    oilUpToSubmodule F n v d i ≃ₗ[F] ({ s : Finset (Fin n) // s ∈ monomialSetUpToOil n v d i } → F)
    where
  toFun x s := sqfreeEquiv F n x.1 s.1
  map_add' x y := by ext s; simp
  map_smul' c x := by ext s; simp
  invFun f := ⟨∑ s : { s : Finset (Fin n) // s ∈ monomialSetUpToOil n v d i },
      f s • sqfreeMonomial F s.1,
    Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨s.1, s.2, rfl⟩)⟩
  left_inv x := by
    ext1
    apply (sqfreeEquiv F n).injective
    ext t
    simp only [map_sum, LinearMap.map_smul, Finset.sum_apply, Pi.smul_apply, sqfreeEquiv_apply,
      sqfreeCoordLinear_sqfreeMonomial, smul_eq_mul]
    by_cases ht : t ∈ monomialSetUpToOil n v d i
    · let t' : { s : Finset (Fin n) // s ∈ monomialSetUpToOil n v d i } := ⟨t, ht⟩
      rw [Finset.sum_eq_single t']
      · simp [t']
      · intro s _ hne
        have hval : s.1 ≠ t := fun h ↦ hne (Subtype.ext h)
        simp [hval]
      · intro habs; exact absurd (Finset.mem_univ t') habs
    · rw [Finset.sum_eq_zero]
      · rcases (mem_oilUpToSubmodule_iff F).mp x.2 with ⟨hxdeg, hvan⟩
        by_cases htd : t.card = d
        · have hnotle : ¬ oilCount v t ≤ i := fun hle ↦ ht (mem_monomialSetUpToOil.mpr ⟨htd, hle⟩)
          rw [← sqfreeEquiv_apply]
          exact (hvan t htd (Nat.lt_of_not_ge hnotle)).symm
        · exact ((mem_gradedComponent_two_iff F).mp hxdeg t htd).symm
      · intro s _
        have hval : s.1 ≠ t := fun h ↦ ht (h ▸ s.2)
        simp [hval]
  right_inv f := by
    ext s
    simp only [map_sum, LinearMap.map_smul, Finset.sum_apply, Pi.smul_apply, sqfreeEquiv_apply,
      sqfreeCoordLinear_sqfreeMonomial, smul_eq_mul]
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ hne
      have hval : t.1 ≠ s.1 := fun h ↦ hne (Subtype.ext h)
      simp [hval]
    · intro habs; exact absurd (Finset.mem_univ s) habs

/-- Exact dimension `dim_F Span(𝓝^i_d) = etaCount n v d i` when `v ≤ n`. -/
theorem finrank_oilUpToSubmodule (F : Type*) [Field F] {n v : ℕ} (hv : v ≤ n) (d i : ℕ) :
    Module.finrank F (oilUpToSubmodule F n v d i) = etaCount n v d i := by
  rw [LinearEquiv.finrank_eq (oilUpToSubmoduleEquiv F n v d i), Module.finrank_pi, Fintype.card_coe,
    card_monomialSetUpToOil hv]

/-- Every homogeneous quadratic Oil-and-Vinegar polynomial `P ∈ F[x₁, ..., xₙ]` projects modulo
field equations into `oilUpToSubmodule F n v 2 1 = Span(𝓝^1_2)` (`main.tex:481`). -/
theorem mk_mem_oilUpToSubmodule_two_one {F : Type*} [CommRing F] {n v : ℕ}
    {P : MvPolynomial (Fin n) F} (hP_hom : P.IsHomogeneous 2) (hP_ov : IsOilVinegar v P) :
    Ideal.Quotient.mk (gradedFieldIdeal F 2 n) P ∈ oilUpToSubmodule F n v 2 1 := by
  rw [mem_oilUpToSubmodule_iff]
  refine ⟨(mem_gradedComponent_iff F).mpr ⟨P, hP_hom, rfl⟩, fun s _ ho ↦ ?_⟩
  rw [sqfreeEquiv_apply, sqfreeCoordLinear_mk]
  by_contra hne
  have hmem : sqfreeExponent s ∈ P.support := mem_support_iff.mpr hne
  have hle : oilDegree v (sqfreeExponent s) ≤ 1 := (isOilVinegar_def v P).mp hP_ov |>.2 _ hmem
  rw [oilDegree_sqfreeExponent] at hle
  omega

/-- Multiplication rule `𝓜^i_{d-2} · 𝓝^1_2 ⊆ Span(𝓜^i_d) ⊔ Span(𝓜^{i+1}_d)` (`main.tex:481-482`). -/
theorem mul_mem_oilExact_sup_succ {F : Type*} [CommRing F] {n v d i : ℕ} (hd : 2 ≤ d)
    {g p : GradedFieldQuotient F 2 n}
    (hg : g ∈ oilExactSubmodule F n v (d - 2) i)
    (hp : p ∈ oilUpToSubmodule F n v 2 1) :
    g * p ∈ oilExactSubmodule F n v d i ⊔ oilExactSubmodule F n v d (i + 1) := by
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [add_mul]; exact Submodule.add_mem _ ha hb)
    (fun c a _ ha ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha) hg
  rintro _ ⟨s, hs, rfl⟩
  rcases mem_monomialSetExactOil.mp hs with ⟨hscard, hsoil⟩
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [mul_add]; exact Submodule.add_mem _ ha hb)
    (fun c a _ ha ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha) hp
  rintro _ ⟨t, ht, rfl⟩
  rcases mem_monomialSetUpToOil.mp ht with ⟨htcard, htoil⟩
  rw [sqfreeMonomial_mul]
  split_ifs with hdisj
  · have hucard : (s ∪ t).card = d := by
      rw [Finset.card_union_of_disjoint hdisj, hscard, htcard]; omega
    have huoil : oilCount v (s ∪ t) = i + oilCount v t := by
      rw [oilCount_union_of_disjoint v hdisj, hsoil]
    rcases Nat.eq_zero_or_pos (oilCount v t) with ho0 | ho1
    · apply Submodule.mem_sup_left
      exact Submodule.subset_span
        ⟨s ∪ t, mem_monomialSetExactOil.mpr ⟨hucard, by omega⟩, rfl⟩
    · have ho_eq1 : oilCount v t = 1 := by omega
      apply Submodule.mem_sup_right
      exact Submodule.subset_span
        ⟨s ∪ t, mem_monomialSetExactOil.mpr ⟨hucard, by omega⟩, rfl⟩
  · exact Submodule.zero_mem _

/-- Multiplication rule `𝓝^i_{d-2} · 𝓝^1_2 ⊆ Span(𝓝^{i+1}_d)` (`main.tex:483`), generalized to any
multiplier oil bound `i` and factor oil bound `k` (`𝓝^i_{d-2} · 𝓝^k_2 ⊆ Span(𝓝^{i+k}_d)`). -/
theorem mul_mem_oilUpTo_add {F : Type*} [CommRing F] {n v d i k : ℕ} (hd : 2 ≤ d)
    {g p : GradedFieldQuotient F 2 n}
    (hg : g ∈ oilUpToSubmodule F n v (d - 2) i)
    (hp : p ∈ oilUpToSubmodule F n v 2 k) :
    g * p ∈ oilUpToSubmodule F n v d (i + k) := by
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [add_mul]; exact Submodule.add_mem _ ha hb)
    (fun c a _ ha ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha) hg
  rintro _ ⟨s, hs, rfl⟩
  rcases mem_monomialSetUpToOil.mp hs with ⟨hscard, hsoil⟩
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [mul_add]; exact Submodule.add_mem _ ha hb)
    (fun c a _ ha ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha) hp
  rintro _ ⟨t, ht, rfl⟩
  rcases mem_monomialSetUpToOil.mp ht with ⟨htcard, htoil⟩
  rw [sqfreeMonomial_mul]
  split_ifs with hdisj
  · have hucard : (s ∪ t).card = d := by
      rw [Finset.card_union_of_disjoint hdisj, hscard, htcard]; omega
    have huoil : oilCount v (s ∪ t) ≤ i + k := by
      rw [oilCount_union_of_disjoint v hdisj]; omega
    exact Submodule.subset_span ⟨s ∪ t, mem_monomialSetUpToOil.mpr ⟨hucard, huoil⟩, rfl⟩
  · exact Submodule.zero_mem _

end OilPartition

/-! ### Unconditional bounds and monotonicity of `firstFallDegree` (`main.tex:525-531`) -/

section FirstFallProperties

private lemma sqfree_char2_neg {n : ℕ} (x : GradedFieldQuotient (ZMod 2) 2 n) : -x = x := by
  have h1 : (-1 : ZMod 2) = 1 := by decide
  calc -x = (-1 : ZMod 2) • x := (neg_one_smul (ZMod 2) x).symm
    _ = (1 : ZMod 2) • x := by rw [h1]
    _ = x := one_smul _ x

/-- Degree-`k` homogeneous projection on `GradedFieldQuotient F 2 n`. -/
def homogProj (F : Type*) [CommRing F] (n k : ℕ) :
    GradedFieldQuotient F 2 n →ₗ[F] GradedFieldQuotient F 2 n :=
  (sqfreeEquiv F n).symm.toLinearMap.comp <|
    ({ toFun := fun (f : Finset (Fin n) → F) s ↦ if s.card = k then f s else 0
       map_add' := fun f g ↦ by ext s; simp only [Pi.add_apply]; split_ifs <;> simp
       map_smul' := fun c f ↦ by
         ext s; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp } :
      (Finset (Fin n) → F) →ₗ[F] (Finset (Fin n) → F)).comp (sqfreeEquiv F n).toLinearMap

lemma sqfreeCoordLinear_homogProj (F : Type*) [CommRing F] {n k : ℕ}
    (x : GradedFieldQuotient F 2 n) (s : Finset (Fin n)) :
    sqfreeCoordLinear F n (homogProj F n k x) s =
      if s.card = k then sqfreeCoordLinear F n x s else 0 := by
  rw [← sqfreeEquiv_apply, ← sqfreeEquiv_apply]
  change (sqfreeEquiv F n ((sqfreeEquiv F n).symm _)) s = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

lemma homogProj_mem_gradedComponent (F : Type*) [CommRing F] (n k : ℕ)
    (x : GradedFieldQuotient F 2 n) :
    homogProj F n k x ∈ gradedComponent F 2 n k := by
  rw [mem_gradedComponent_two_iff]
  intro s hne
  rw [sqfreeCoordLinear_homogProj, ite_eq_right_iff.mpr fun h ↦ absurd h hne]

lemma homogProj_of_mem_gradedComponent {F : Type*} [CommRing F] {n d k : ℕ}
    {x : GradedFieldQuotient F 2 n} (hx : x ∈ gradedComponent F 2 n d) :
    homogProj F n k x = if d = k then x else 0 := by
  apply (sqfreeEquiv F n).injective
  ext s
  rw [apply_ite (fun y ↦ sqfreeEquiv F n y s)]
  simp only [sqfreeEquiv_apply, sqfreeCoordLinear_homogProj, map_zero, Pi.zero_apply]
  split_ifs with hsk hdk hdk
  · rfl
  · subst hsk
    exact (mem_gradedComponent_two_iff F).mp hx s (Ne.symm hdk)
  · subst hdk
    exact ((mem_gradedComponent_two_iff F).mp hx s hsk).symm
  · rfl

lemma homogProj_sqfreeMonomial_mul {F : Type*} [CommRing F] {n : ℕ}
    (s : Finset (Fin n)) (k : ℕ) (y : GradedFieldQuotient F 2 n) :
    homogProj F n k (sqfreeMonomial F s * y) =
      if s.card ≤ k then sqfreeMonomial F s * homogProj F n (k - s.card) y else 0 := by
  have hy : y = ∑ t : Finset (Fin n), sqfreeEquiv F n y t • sqfreeMonomial F t := by
    rw [← sqfreeEquiv_symm_apply]; exact ((sqfreeEquiv F n).symm_apply_apply y).symm
  conv_lhs => rw [hy, Finset.mul_sum, map_sum]
  split_ifs with hsk
  · have hrhs : homogProj F n (k - s.card) y =
        ∑ t : Finset (Fin n),
          (if t.card = k - s.card then sqfreeEquiv F n y t else 0) • sqfreeMonomial F t := by
      rw [← sqfreeEquiv_symm_apply]
      rfl
    rw [hrhs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [mul_smul_comm, map_smul, mul_smul_comm, sqfreeMonomial_mul]
    split_ifs with hdisj htk
    · have hucard : (s ∪ t).card = k := by
        rw [Finset.card_union_of_disjoint hdisj, htk]; omega
      rw [homogProj_of_mem_gradedComponent (hucard ▸ sqfreeMonomial_mem_gradedComponent F (s ∪ t)),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · have hucard : (s ∪ t).card ≠ k := by
        rw [Finset.card_union_of_disjoint hdisj]; omega
      rw [homogProj_of_mem_gradedComponent (sqfreeMonomial_mem_gradedComponent F (s ∪ t)),
        ite_eq_right_iff.mpr fun h ↦ absurd h hucard, smul_zero, zero_smul]
    · simp
    · simp
  · refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [mul_smul_comm, map_smul, sqfreeMonomial_mul]
    split_ifs with hdisj
    · have hne : (s ∪ t).card ≠ k := by
        rw [Finset.card_union_of_disjoint hdisj]; omega
      rw [homogProj_of_mem_gradedComponent (sqfreeMonomial_mem_gradedComponent F (s ∪ t)),
        ite_eq_right_iff.mpr fun h ↦ absurd h hne, smul_zero]
    · simp

private def trivialGenSet {n m : ℕ} (f : Fin m → GradedFieldQuotient (ZMod 2) 2 n) :
    Set (Fin m → GradedFieldQuotient (ZMod 2) 2 n) :=
  (Set.range fun p : Fin m × Fin m ↦ koszulSyzygy f p.1 p.2) ∪
    (Set.range fun i : Fin m ↦ fieldSyzygy f i)

private lemma trivialGen_mem_graded_two {n m : ℕ}
    {f : Fin m → GradedFieldQuotient (ZMod 2) 2 n}
    (hf : ∀ i, f i ∈ gradedComponent (ZMod 2) 2 n 2)
    {u : Fin m → GradedFieldQuotient (ZMod 2) 2 n} (hu : u ∈ trivialGenSet f) (l : Fin m) :
    u l ∈ gradedComponent (ZMod 2) 2 n 2 := by
  rcases hu with ⟨⟨i, j⟩, rfl⟩ | ⟨i, rfl⟩
  · dsimp only
    rw [koszulSyzygy_def, Pi.sub_apply]
    refine Submodule.sub_mem _ ?_ ?_
    · by_cases hil : i = l
      · subst hil; simpa using hf j
      · simp [Pi.single_eq_of_ne (Ne.symm hil)]
    · by_cases hjl : j = l
      · subst hjl; simpa using hf i
      · simp [Pi.single_eq_of_ne (Ne.symm hjl)]
  · dsimp only
    rw [fieldSyzygy_eq_single f i (sq_eq_zero_of_mem_gradedComponent_zmod2 (by decide) (hf i))
      (by decide)]
    simp only [Nat.reduceSub, pow_one]
    by_cases hil : i = l
    · subst hil; simpa using hf i
    · simp [Pi.single_eq_of_ne (Ne.symm hil)]

private def homogTrivialSpan {n m : ℕ} (f : Fin m → GradedFieldQuotient (ZMod 2) 2 n) (k : ℕ) :
    Submodule (ZMod 2) (Fin m → GradedFieldQuotient (ZMod 2) 2 n) :=
  if 2 ≤ k then
    Submodule.span (ZMod 2)
      { v | ∃ a ∈ gradedComponent (ZMod 2) 2 n (k - 2), ∃ u ∈ trivialGenSet f, a • u = v }
  else
    ⊥

private lemma tupleHomogProj_mem_homogTrivialSpan {n m : ℕ}
    {f : Fin m → GradedFieldQuotient (ZMod 2) 2 n}
    (hf : ∀ i, f i ∈ gradedComponent (ZMod 2) 2 n 2)
    {g : Fin m → GradedFieldQuotient (ZMod 2) 2 n} (hg : g ∈ trivialSyzygyModule f) (k : ℕ) :
    (fun l ↦ homogProj (ZMod 2) n k (g l)) ∈ homogTrivialSpan f k := by
  rw [trivialSyzygyModule_def] at hg
  revert k
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · intro u hu k
    unfold homogTrivialSpan
    by_cases hk2 : k = 2
    · subst hk2
      simp only [le_rfl, ↓reduceIte, Nat.sub_self]
      have heq : (fun l ↦ homogProj (ZMod 2) n 2 (u l)) =
          (1 : GradedFieldQuotient (ZMod 2) 2 n) • u := by
        ext l
        rw [homogProj_of_mem_gradedComponent (trivialGen_mem_graded_two hf hu l),
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Pi.smul_apply, one_smul]
      rw [heq]
      exact Submodule.subset_span ⟨1, gradedComponent_zero_one (ZMod 2) 2 n, u, hu, rfl⟩
    · have hzero : (fun l ↦ homogProj (ZMod 2) n k (u l)) = 0 := by
        ext l
        rw [homogProj_of_mem_gradedComponent (trivialGen_mem_graded_two hf hu l),
          ite_eq_right_iff.mpr fun h ↦ absurd h.symm hk2, Pi.zero_apply]
      rw [hzero]
      exact Submodule.zero_mem _
  · intro k
    have h0 : (fun l : Fin m ↦ homogProj (ZMod 2) n k ((0 : Fin m → _) l)) = 0 := by ext; simp
    rw [h0]; exact Submodule.zero_mem _
  · intro x y _ _ ihx ihy k
    have hadd : (fun l ↦ homogProj (ZMod 2) n k ((x + y) l)) =
        (fun l ↦ homogProj (ZMod 2) n k (x l)) + (fun l ↦ homogProj (ZMod 2) n k (y l)) := by
      ext l; simp
    rw [hadd]; exact Submodule.add_mem _ (ihx k) (ihy k)
  · intro c x _ ihx k
    have hc : c = ∑ s : Finset (Fin n), sqfreeEquiv (ZMod 2) n c s • sqfreeMonomial (ZMod 2) s := by
      rw [← sqfreeEquiv_symm_apply]; exact ((sqfreeEquiv (ZMod 2) n).symm_apply_apply c).symm
    have hsum : (fun l ↦ homogProj (ZMod 2) n k ((c • x) l)) =
        ∑ s : Finset (Fin n), sqfreeEquiv (ZMod 2) n c s •
          (fun l ↦ homogProj (ZMod 2) n k (sqfreeMonomial (ZMod 2) s * x l)) := by
      ext l
      conv_lhs => rw [Pi.smul_apply, smul_eq_mul, hc, Finset.sum_mul, map_sum]
      simp [Finset.sum_apply]
    rw [hsum]
    refine Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ ?_
    have hmul : (fun l ↦ homogProj (ZMod 2) n k (sqfreeMonomial (ZMod 2) s * x l)) =
        if s.card ≤ k then
          sqfreeMonomial (ZMod 2) s • (fun l ↦ homogProj (ZMod 2) n (k - s.card) (x l))
        else 0 := by
      ext l
      rw [homogProj_sqfreeMonomial_mul]
      split_ifs <;> rfl
    rw [hmul]
    split_ifs with hsk
    · by_cases hrem : 2 ≤ k - s.card
      · have hk2 : 2 ≤ k := by omega
        have hx_mem := ihx (k - s.card)
        unfold homogTrivialSpan at hx_mem ⊢
        simp only [hrem, hk2, ↓reduceIte] at hx_mem ⊢
        let smulMap : (Fin m → GradedFieldQuotient (ZMod 2) 2 n) →ₗ[ZMod 2]
            (Fin m → GradedFieldQuotient (ZMod 2) 2 n) :=
          { toFun := fun w ↦ sqfreeMonomial (ZMod 2) s • w
            map_add' := fun a b ↦ smul_add _ a b
            map_smul' := fun r a ↦ smul_comm _ r a }
        change smulMap (fun l ↦ homogProj (ZMod 2) n (k - s.card) (x l)) ∈ _
        refine Submodule.span_induction ?_ (by simp)
          (fun a b _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
          (fun r a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hx_mem
        rintro _ ⟨a, ha, u, hu, rfl⟩
        change sqfreeMonomial (ZMod 2) s • (a • u) ∈ _
        rw [smul_smul]
        refine Submodule.subset_span ⟨sqfreeMonomial (ZMod 2) s * a, ?_, u, hu, rfl⟩
        have hmem_mul := gradedComponent_mul_mem (ZMod 2)
          (sqfreeMonomial_mem_gradedComponent (ZMod 2) s) ha
        have hdeg_eq : s.card + (k - s.card - 2) = k - 2 := by omega
        rwa [hdeg_eq] at hmem_mul
      · have hx0 := ihx (k - s.card)
        unfold homogTrivialSpan at hx0
        simp only [hrem, ↓reduceIte, Submodule.mem_bot] at hx0
        rw [hx0, smul_zero]
        exact Submodule.zero_mem _
    · exact Submodule.zero_mem _

/-- Every element `g ∈ trivialSyzygyModule f` of a homogeneous quadratic system `f : Fin m → S₂`
has degree-`2` homogeneous projection inside the `𝔽₂`-span of Koszul and field-equation
generators of `f`. -/
theorem tupleHomogProj_two_mem_span_gens {n m : ℕ}
    {f : Fin m → GradedFieldQuotient (ZMod 2) 2 n}
    (hf : ∀ i, f i ∈ gradedComponent (ZMod 2) 2 n 2)
    {g : Fin m → GradedFieldQuotient (ZMod 2) 2 n} (hg : g ∈ trivialSyzygyModule f) :
    (fun l ↦ homogProj (ZMod 2) n 2 (g l)) ∈
      Submodule.span (ZMod 2)
        ((Set.range fun p : Fin m × Fin m ↦ koszulSyzygy f p.1 p.2) ∪
          (Set.range fun i : Fin m ↦ fieldSyzygy f i)) := by
  have hmem := tupleHomogProj_mem_homogTrivialSpan hf hg 2
  unfold homogTrivialSpan at hmem
  simp only [le_rfl, ↓reduceIte, Nat.sub_self] at hmem
  refine Submodule.span_le.mpr ?_ hmem
  rintro _ ⟨a, ha0, u, hu, rfl⟩
  rcases (mem_gradedComponent_zero_iff (ZMod 2)).mp ha0 with ⟨c, rfl⟩
  have hsc : (algebraMap (ZMod 2) (GradedFieldQuotient (ZMod 2) 2 n) c) • u = c • u := by
    ext l; simp [Algebra.smul_def]
  rw [hsc]
  exact Submodule.smul_mem _ c (Submodule.subset_span hu)

/-- For any homogeneous quadratic tuple `f` over `S₂` and any degree `d < 4`, the degree-`d`
trivial syzygy space `T(f)_d` vanishes (`trivialSyzygySubmodule f d = ⊥`). -/
theorem trivialSyzygySubmodule_eq_bot_of_lt_four {n m d : ℕ} (hd : d < 4)
    {f : Fin m → GradedFieldQuotient (ZMod 2) 2 n}
    (hf : ∀ i, f i ∈ gradedComponent (ZMod 2) 2 n 2) :
    trivialSyzygySubmodule f d = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rcases (mem_trivialSyzygySubmodule_iff f).mp hg with ⟨hgT, hgS⟩
  rcases (mem_homogTupleSubmodule_iff).mp ((mem_syzygySubmodule_iff f).mp hgS).1 with
    ⟨hd2, hgdeg⟩ | ⟨_, hg0⟩
  · have hproj : (fun l ↦ homogProj (ZMod 2) n (d - 2) (g l)) = g := by
      ext l
      rw [homogProj_of_mem_gradedComponent (hgdeg l), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hmem := tupleHomogProj_mem_homogTrivialSpan hf hgT (d - 2)
    rw [hproj] at hmem
    have hnot : ¬ 2 ≤ d - 2 := by omega
    unfold homogTrivialSpan at hmem
    simpa [hnot] using hmem
  · exact hg0

/-- At degree `d = 4`, `dim_{𝔽₂} T(f)_4 ≤ binom(m + 1, 2)` for every homogeneous quadratic tuple
`f : Fin m → S₂`. -/
theorem finrank_trivialSyzygySubmodule_four_le {n m : ℕ}
    (f : Fin m → GradedFieldQuotient (ZMod 2) 2 n)
    (hf : ∀ i, f i ∈ gradedComponent (ZMod 2) 2 n 2) :
    Module.finrank (ZMod 2) (trivialSyzygySubmodule f 4) ≤ (m + 1).choose 2 := by
  let S : Finset (Fin m × Fin m) := Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2
  let genMap : S ⊕ Fin m → (Fin m → GradedFieldQuotient (ZMod 2) 2 n) :=
    Sum.elim (fun p ↦ koszulSyzygy f p.1.1 p.1.2) (fun i ↦ fieldSyzygy f i)
  have hle : trivialSyzygySubmodule f 4 ≤ Submodule.span (ZMod 2) (Set.range genMap) := by
    intro g hg
    rcases (mem_trivialSyzygySubmodule_iff f).mp hg with ⟨hgT, hgS⟩
    rcases (mem_homogTupleSubmodule_iff).mp ((mem_syzygySubmodule_iff f).mp hgS).1 with
      ⟨_, hgdeg⟩ | ⟨hlt, _⟩
    · have hproj : (fun l ↦ homogProj (ZMod 2) n 2 (g l)) = g := by
        ext l
        exact (homogProj_of_mem_gradedComponent (hgdeg l)).trans (by simp)
      have hmem := tupleHomogProj_mem_homogTrivialSpan hf hgT 2
      rw [hproj] at hmem
      unfold homogTrivialSpan at hmem
      simp only [le_rfl, ↓reduceIte, Nat.sub_self] at hmem
      refine Submodule.span_le.mpr ?_ hmem
      rintro _ ⟨a, ha0, u, hu, rfl⟩
      rcases (mem_gradedComponent_zero_iff (ZMod 2)).mp ha0 with ⟨c, rfl⟩
      have hsmul : (algebraMap (ZMod 2) (GradedFieldQuotient (ZMod 2) 2 n) c) • u = c • u := by
        ext l; simp [Algebra.smul_def]
      rw [hsmul]
      refine Submodule.smul_mem _ c ?_
      rcases hu with ⟨⟨i, j⟩, rfl⟩ | ⟨i, rfl⟩
      · dsimp only
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact Submodule.subset_span ⟨Sum.inl ⟨(i, j), by simp [S, hij]⟩, rfl⟩
        · have h0 : koszulSyzygy f i i = 0 := by rw [koszulSyzygy_def, sub_self]
          rw [h0]; exact Submodule.zero_mem _
        · have hsymm : koszulSyzygy f i j = koszulSyzygy f j i := by
            ext l
            simp only [koszulSyzygy_def, Pi.sub_apply, sub_eq_add_neg, sqfree_char2_neg]
            exact add_comm _ _
          rw [hsymm]
          exact Submodule.subset_span ⟨Sum.inl ⟨(j, i), by simp [S, hji]⟩, rfl⟩
      · exact Submodule.subset_span ⟨Sum.inr i, rfl⟩
    · omega
  have hS_card : S.card = m.choose 2 := by
    have hbij : S.card = ((Finset.univ : Finset (Fin m)).powersetCard 2).card := by
      refine Finset.card_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin m))) ?_ ?_ ?_
      · intro p hp
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hlt)⟩
      · intro p hp q hq heq
        have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        have hq_lt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
        have hm1 : p.1 ∈ ({q.1, q.2} : Finset (Fin m)) :=
          heq ▸ Finset.mem_insert_self p.1 {p.2}
        have hm2 : p.2 ∈ ({q.1, q.2} : Finset (Fin m)) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p.2)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
        · exact absurd (h1.trans h2.symm) (ne_of_lt hp_lt)
        · exact Prod.ext h1 h2
        · exact absurd (h1 ▸ h2 ▸ hq_lt) (not_lt_of_gt hp_lt)
        · exact absurd (h1.trans h2.symm) (ne_of_lt hp_lt)
      · intro t ht
        rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp ht).2 with ⟨a, b, hab, rfl⟩
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exact ⟨(a, b), by simp [S, hlt], rfl⟩
        · exact absurd rfl hab
        · exact ⟨(b, a), by simp [S, hgt], Finset.pair_comm b a⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_fin]
  have hfin : Module.Finite (ZMod 2) (Submodule.span (ZMod 2) (Set.range genMap)) :=
    Module.Finite.span_of_finite (ZMod 2) (Set.finite_range genMap)
  have hcard_dom : Fintype.card (S ⊕ Fin m) = (m + 1).choose 2 := by
    rw [Fintype.card_sum, Fintype.card_coe, hS_card, Fintype.card_fin, Nat.choose_succ_succ,
      Nat.choose_one_right, add_comm]
  calc Module.finrank (ZMod 2) (trivialSyzygySubmodule f 4)
    _ ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range genMap)) :=
        Submodule.finrank_mono hle
    _ ≤ Fintype.card (S ⊕ Fin m) := finrank_range_le_card genMap
    _ = (m + 1).choose 2 := hcard_dom

private lemma syzygyQuotient_not_nontrivial_of_lt_two {F : Type*} [CommRing F] {q n m d : ℕ}
    (hd : d < 2) (f : Fin m → GradedFieldQuotient F q n) :
    ¬ Nontrivial (syzygyQuotient f d) := by
  rw [nontrivial_syzygyQuotient_iff]
  have hbot : syzygySubmodule f d = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    rcases (mem_homogTupleSubmodule_iff).mp ((mem_syzygySubmodule_iff f).mp hg).1 with
      ⟨hd2, _⟩ | ⟨_, hg0⟩
    · omega
    · exact hg0
  simp [hbot]

private lemma mem_trivialSyzygySubmodule_snoc_decomp {n m d : ℕ} (hd : 4 ≤ d)
    {f : Fin m → GradedFieldQuotient (ZMod 2) 2 n}
    (hf : ∀ i, f i ∈ gradedComponent (ZMod 2) 2 n 2)
    {q : GradedFieldQuotient (ZMod 2) 2 n} (hq : q ∈ gradedComponent (ZMod 2) 2 n 2)
    {h : Fin (m + 1) → GradedFieldQuotient (ZMod 2) 2 n}
    (hh : h ∈ trivialSyzygySubmodule (Fin.snoc f q) d) :
    ∃ (t : Fin m → GradedFieldQuotient (ZMod 2) 2 n),
      t ∈ trivialSyzygyModule f ∧
      ∃ (b : Fin m → GradedFieldQuotient (ZMod 2) 2 n) (c : GradedFieldQuotient (ZMod 2) 2 n),
        (∀ i, b i ∈ gradedComponent (ZMod 2) 2 n (d - 4)) ∧
        c ∈ gradedComponent (ZMod 2) 2 n (d - 4) ∧
        (∀ i : Fin m, h i.castSucc = t i + b i * q) ∧
        h (Fin.last m) = (∑ i : Fin m, b i * f i) + c * q := by
  have hfq : ∀ l : Fin (m + 1),
      (Fin.snoc f q : Fin (m + 1) → GradedFieldQuotient (ZMod 2) 2 n) l ∈
        gradedComponent (ZMod 2) 2 n 2 := by
    intro l; rcases Fin.eq_castSucc_or_eq_last l with ⟨i, rfl⟩ | rfl
    · simpa using hf i
    · simpa using hq
  rcases (mem_trivialSyzygySubmodule_iff _).mp hh with ⟨hhT, hhS⟩
  rcases (mem_homogTupleSubmodule_iff).mp ((mem_syzygySubmodule_iff _).mp hhS).1 with
    ⟨_, hhdeg⟩ | ⟨hlt, _⟩
  · have hproj : (fun l ↦ homogProj (ZMod 2) n (d - 2) (h l)) = h := by
      ext l
      exact (homogProj_of_mem_gradedComponent (hhdeg l)).trans (by simp)
    have hmem := tupleHomogProj_mem_homogTrivialSpan hfq hhT (d - 2)
    rw [hproj] at hmem
    have hd2 : 2 ≤ d - 2 := by omega
    have hsub4 : d - 2 - 2 = d - 4 := by omega
    unfold homogTrivialSpan at hmem
    simp only [hd2, ↓reduceIte, hsub4] at hmem
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨a, ha, u, hu, rfl⟩
      rcases hu with ⟨⟨p1, p2⟩, rfl⟩ | ⟨p1, rfl⟩
      · dsimp only
        refine Fin.lastCases ?_ (fun i ↦ ?_) p1
        · refine Fin.lastCases ?_ (fun j ↦ ?_) p2
          · refine ⟨0, Submodule.zero_mem _, 0, 0, fun _ ↦ Submodule.zero_mem _,
              Submodule.zero_mem _, fun _ ↦ ?_, ?_⟩ <;> simp [koszulSyzygy_def]
          · refine ⟨0, Submodule.zero_mem _, Pi.single j a, 0,
              fun k ↦ by by_cases hjk : j = k
                         · subst hjk; simpa using ha
                         · simp [Pi.single_eq_of_ne (Ne.symm hjk)],
              Submodule.zero_mem _, fun k ↦ ?_, ?_⟩
            · rw [koszulSyzygy_def, Pi.smul_apply, Pi.sub_apply, sub_eq_add_neg, sqfree_char2_neg]
              simp only [zero_add, Pi.zero_apply, Fin.snoc_last]
              rw [Pi.single_eq_of_ne (Fin.castSucc_lt_last k).ne, zero_add]
              by_cases hjk : j = k
              · subst hjk; simp [smul_eq_mul]
              · have hne2 : k.castSucc ≠ j.castSucc := fun h ↦ hjk (Fin.castSucc_inj.mp h).symm
                rw [Pi.single_eq_of_ne hne2, Pi.single_eq_of_ne (Ne.symm hjk), smul_zero, zero_mul]
            · rw [koszulSyzygy_def, Pi.smul_apply, Pi.sub_apply, sub_eq_add_neg, sqfree_char2_neg]
              simp only [Pi.single_eq_same, Fin.snoc_castSucc, zero_mul, add_zero]
              rw [Pi.single_eq_of_ne (Fin.castSucc_lt_last j).ne', add_zero, smul_eq_mul]
              symm; rw [Finset.sum_eq_single j]
              · simp
              · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
              · intro habs; exact absurd (Finset.mem_univ j) habs
        · refine Fin.lastCases ?_ (fun j ↦ ?_) p2
          · refine ⟨0, Submodule.zero_mem _, Pi.single i a, 0,
              fun k ↦ by by_cases hik : i = k
                         · subst hik; simpa using ha
                         · simp [Pi.single_eq_of_ne (Ne.symm hik)],
              Submodule.zero_mem _, fun k ↦ ?_, ?_⟩
            · rw [koszulSyzygy_def, Pi.smul_apply, Pi.sub_apply, sub_eq_add_neg, sqfree_char2_neg]
              simp only [zero_add, Pi.zero_apply, Fin.snoc_last]
              rw [Pi.single_eq_of_ne (Fin.castSucc_lt_last k).ne, add_zero]
              by_cases hik : i = k
              · subst hik; simp [smul_eq_mul]
              · have hne2 : k.castSucc ≠ i.castSucc := fun h ↦ hik (Fin.castSucc_inj.mp h).symm
                rw [Pi.single_eq_of_ne hne2, Pi.single_eq_of_ne (Ne.symm hik), smul_zero, zero_mul]
            · rw [koszulSyzygy_def, Pi.smul_apply, Pi.sub_apply, sub_eq_add_neg, sqfree_char2_neg]
              simp only [Pi.single_eq_same, Fin.snoc_castSucc, zero_mul, add_zero]
              rw [Pi.single_eq_of_ne (Fin.castSucc_lt_last i).ne', zero_add, smul_eq_mul]
              symm; rw [Finset.sum_eq_single i]
              · simp
              · intro k _ hki; simp [Pi.single_eq_of_ne hki]
              · intro habs; exact absurd (Finset.mem_univ i) habs
          · refine ⟨a • koszulSyzygy f i j,
              Submodule.smul_mem _ a ((trivialSyzygyModule_def f).symm ▸
                Submodule.subset_span (Or.inl ⟨(i, j), rfl⟩)),
              0, 0, fun _ ↦ Submodule.zero_mem _, Submodule.zero_mem _, fun k ↦ ?_, ?_⟩
            · simp only [koszulSyzygy_def, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, zero_mul,
                add_zero]
              congr 2 <;>
                simp [Pi.single_apply, Fin.castSucc_inj, Fin.snoc_castSucc]
            · simp only [koszulSyzygy_def, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, zero_mul,
                Finset.sum_const_zero, add_zero]
              rw [Pi.single_eq_of_ne (Fin.castSucc_lt_last i).ne',
                Pi.single_eq_of_ne (Fin.castSucc_lt_last j).ne', sub_self, smul_zero]
      · dsimp only
        refine Fin.lastCases ?_ (fun i ↦ ?_) p1
        · refine ⟨0, Submodule.zero_mem _, 0, a, fun _ ↦ Submodule.zero_mem _, ha, fun k ↦ ?_, ?_⟩
          · rw [fieldSyzygy_eq_single _ _
              (sq_eq_zero_of_mem_gradedComponent_zmod2 (by decide) (hfq (Fin.last m))) (by decide)]
            simp
          · rw [fieldSyzygy_eq_single _ _
              (sq_eq_zero_of_mem_gradedComponent_zmod2 (by decide) (hfq (Fin.last m))) (by decide)]
            simp [smul_eq_mul]
        · refine ⟨a • fieldSyzygy f i,
            Submodule.smul_mem _ a ((trivialSyzygyModule_def f).symm ▸
              Submodule.subset_span (Or.inr ⟨i, rfl⟩)),
            0, 0, fun _ ↦ Submodule.zero_mem _, Submodule.zero_mem _, fun k ↦ ?_, ?_⟩
          · rw [fieldSyzygy_eq_single _ _
              (sq_eq_zero_of_mem_gradedComponent_zmod2 (by decide) (hfq i.castSucc)) (by decide),
              fieldSyzygy_eq_single f i
              (sq_eq_zero_of_mem_gradedComponent_zmod2 (by decide) (hf i)) (by decide)]
            simp [Pi.single_apply, Fin.castSucc_inj, Fin.snoc_castSucc]
          · rw [fieldSyzygy_eq_single _ _
              (sq_eq_zero_of_mem_gradedComponent_zmod2 (by decide) (hfq i.castSucc)) (by decide)]
            simp
    · exact ⟨0, Submodule.zero_mem _, 0, 0, fun _ ↦ Submodule.zero_mem _, Submodule.zero_mem _,
        by simp, by simp⟩
    · rintro x y _ _ ⟨t1, ht1, b1, c1, hb1, hc1, hx1, hx2⟩ ⟨t2, ht2, b2, c2, hb2, hc2, hy1, hy2⟩
      refine ⟨t1 + t2, Submodule.add_mem _ ht1 ht2, b1 + b2, c1 + c2,
        fun i ↦ Submodule.add_mem _ (hb1 i) (hb2 i), Submodule.add_mem _ hc1 hc2,
        fun i ↦ ?_, ?_⟩
      · simp only [Pi.add_apply, hx1 i, hy1 i, add_mul]; ring
      · simp only [Pi.add_apply, hx2, hy2, add_mul, Finset.sum_add_distrib]; ring
    · rintro r x _ ⟨t, ht, b, c, hb, hc, hx1, hx2⟩
      have hsc : (algebraMap (ZMod 2) (GradedFieldQuotient (ZMod 2) 2 n) r) • t ∈
          trivialSyzygyModule f := Submodule.smul_mem _ _ ht
      refine ⟨(algebraMap (ZMod 2) _ r) • t, hsc, r • b, r • c,
        fun i ↦ Submodule.smul_mem _ r (hb i), Submodule.smul_mem _ r hc, fun i ↦ ?_, ?_⟩
      · have hsm : ∀ y : GradedFieldQuotient (ZMod 2) 2 n,
            (algebraMap (ZMod 2) _ r) • y = r • y := fun y ↦ by
          rw [Algebra.smul_def r y, smul_eq_mul]
        simp only [Pi.smul_apply, hx1 i, smul_add, hsm, smul_mul_assoc]
      · simp only [Pi.smul_apply, hx2, smul_add, Finset.smul_sum, smul_mul_assoc]
  · omega

/-- Single-equation extension: if `syzygyQuotient f d` is nontrivial for homogeneous quadratic
`f` and `q`, then `syzygyQuotient (Fin.snoc f q) d'` is nontrivial for some `d' ≤ d`. -/
theorem exists_nontrivial_syzygyQuotient_snoc_le {n m d : ℕ}
    {f : Fin m → GradedFieldQuotient (ZMod 2) 2 n}
    (hf : ∀ i, f i ∈ gradedComponent (ZMod 2) 2 n 2)
    {q : GradedFieldQuotient (ZMod 2) 2 n} (hq : q ∈ gradedComponent (ZMod 2) 2 n 2)
    (hnt : Nontrivial (syzygyQuotient f d)) :
    ∃ d' ≤ d, Nontrivial (syzygyQuotient (Fin.snoc f q) d') := by
  have hd2 : 2 ≤ d := by
    by_contra hlt; exact syzygyQuotient_not_nontrivial_of_lt_two (Nat.lt_of_not_ge hlt) f hnt
  rcases IsConcreteLE.exists_of_lt ((nontrivial_syzygyQuotient_iff f d).mp hnt) with
    ⟨g, hgS, hgnotT⟩
  have hgnotM : g ∉ trivialSyzygyModule f :=
    fun hm ↦ hgnotT ((mem_trivialSyzygySubmodule_iff f).mpr ⟨hm, hgS⟩)
  rcases (mem_syzygySubmodule_iff f).mp hgS with ⟨hgH, hgeval⟩
  rcases (mem_homogTupleSubmodule_iff).mp hgH with ⟨_, hgdeg⟩ | ⟨hlt, _⟩
  · let g' : Fin (m + 1) → GradedFieldQuotient (ZMod 2) 2 n := Fin.snoc g 0
    have hfq : ∀ l : Fin (m + 1),
        (Fin.snoc f q : Fin (m + 1) → GradedFieldQuotient (ZMod 2) 2 n) l ∈
          gradedComponent (ZMod 2) 2 n 2 := by
      intro l; rcases Fin.eq_castSucc_or_eq_last l with ⟨i, rfl⟩ | rfl
      · simpa using hf i
      · simpa using hq
    have hg'S : g' ∈ syzygySubmodule (Fin.snoc f q) d := by
      rw [mem_syzygySubmodule_iff]
      refine ⟨(mem_homogTupleSubmodule_iff).mpr (Or.inl ⟨hd2, fun l ↦ by
        refine Fin.lastCases ?_ (fun i ↦ ?_) l
        · simp [g']
        · simpa [g'] using hgdeg i⟩), ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp [g', hgeval]
    by_cases hg'T : g' ∈ trivialSyzygySubmodule (Fin.snoc f q) d
    · have hd4 : 4 ≤ d := by
        by_contra hlt4
        have hbot := trivialSyzygySubmodule_eq_bot_of_lt_four (Nat.lt_of_not_ge hlt4) hfq
        rw [hbot, Submodule.mem_bot] at hg'T
        have hg0 : g = 0 := by
          ext i
          simpa [g'] using congrFun hg'T i.castSucc
        exact hgnotM (hg0 ▸ Submodule.zero_mem _)
      rcases mem_trivialSyzygySubmodule_snoc_decomp hd4 hf hq hg'T with
        ⟨t, ht, b, c, hb, hc, hgi, hglast⟩
      let w : Fin (m + 1) → GradedFieldQuotient (ZMod 2) 2 n := Fin.snoc b c
      have hwS : w ∈ syzygySubmodule (Fin.snoc f q) (d - 2) := by
        rw [mem_syzygySubmodule_iff]
        have hd2' : 2 ≤ d - 2 := by omega
        have hsub : d - 2 - 2 = d - 4 := by omega
        refine ⟨(mem_homogTupleSubmodule_iff).mpr (Or.inl ⟨hd2', ?_⟩), ?_⟩
        · rw [hsub]
          intro l
          refine Fin.lastCases ?_ (fun i ↦ ?_) l
          · simpa [w] using hc
          · simpa [w] using hb i
        · rw [Fin.sum_univ_castSucc]
          simpa [w, g'] using hglast.symm
      have hwnotT : w ∉ trivialSyzygySubmodule (Fin.snoc f q) (d - 2) := by
        intro hwT
        by_cases hd6 : 4 ≤ d - 2
        · rcases mem_trivialSyzygySubmodule_snoc_decomp hd6 hf hq hwT with
            ⟨t', ht', b', _, _, _, hbi, _⟩
          have hq2 : q ^ 2 = 0 := sq_eq_zero_of_mem_gradedComponent_zmod2 (by decide) hq
          have hgeq : g = t + q • t' := by
            ext i
            have hi1 := hgi i
            have hi2 := hbi i
            simp only [g', w, Fin.snoc_castSucc] at hi1 hi2
            rw [hi1, hi2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            calc t i + (t' i + b' i * q) * q
              _ = t i + q * t' i + b' i * q ^ 2 := by ring
              _ = t i + q * t' i := by rw [hq2, mul_zero, add_zero]
          exact hgnotM (hgeq ▸ Submodule.add_mem _ ht (Submodule.smul_mem _ q ht'))
        · have hbot := trivialSyzygySubmodule_eq_bot_of_lt_four (Nat.lt_of_not_ge hd6) hfq
          rw [hbot, Submodule.mem_bot] at hwT
          have hgeq : g = t := by
            ext i
            have hi1 := hgi i
            have hbi0 : b i = 0 := by simpa [w] using congrFun hwT i.castSucc
            simpa [g', hbi0] using hi1
          exact hgnotM (hgeq ▸ ht)
      refine ⟨d - 2, by omega, (nontrivial_syzygyQuotient_iff _ _).mpr ?_⟩
      exact lt_of_le_of_ne (trivialSyzygySubmodule_le_syzygySubmodule _ _)
        fun heq ↦ hwnotT (heq ▸ hwS)
    · refine ⟨d, le_rfl, (nontrivial_syzygyQuotient_iff _ _).mpr ?_⟩
      exact lt_of_le_of_ne (trivialSyzygySubmodule_le_syzygySubmodule _ _)
        fun heq ↦ hg'T (heq ▸ hg'S)
  · omega

private lemma nontrivial_syzygyQuotient_reindex {n m₁ m₂ d : ℕ} (σ : Fin m₁ ≃ Fin m₂)
    (f : Fin m₂ → GradedFieldQuotient (ZMod 2) 2 n) :
    Nontrivial (syzygyQuotient (f ∘ σ) d) ↔ Nontrivial (syzygyQuotient f d) := by
  have himp : ∀ {a b : ℕ} (τ : Fin a ≃ Fin b)
      (h : Fin b → GradedFieldQuotient (ZMod 2) 2 n),
      Nontrivial (syzygyQuotient (h ∘ τ) d) → Nontrivial (syzygyQuotient h d) := by
    intro a b τ h hnt
    rcases IsConcreteLE.exists_of_lt ((nontrivial_syzygyQuotient_iff _ d).mp hnt) with
      ⟨g, hgS, hgnotT⟩
    let g' : Fin b → GradedFieldQuotient (ZMod 2) 2 n := g ∘ τ.symm
    have hg'S : g' ∈ syzygySubmodule h d := by
      rcases (mem_syzygySubmodule_iff _).mp hgS with ⟨hgH, hgeval⟩
      rw [mem_syzygySubmodule_iff]
      refine ⟨?_, ?_⟩
      · rcases (mem_homogTupleSubmodule_iff).mp hgH with ⟨hd2, hgdeg⟩ | ⟨hlt, hg0⟩
        · exact (mem_homogTupleSubmodule_iff).mpr (Or.inl ⟨hd2, fun j ↦ hgdeg (τ.symm j)⟩)
        · exact (mem_homogTupleSubmodule_iff).mpr (Or.inr ⟨hlt, by ext j; simp [g', hg0]⟩)
      · rw [← τ.sum_comp]
        simpa [g', Function.comp_apply] using hgeval
    have hg'notM : g' ∉ trivialSyzygyModule h := by
      intro hm
      apply hgnotT
      refine (mem_trivialSyzygySubmodule_iff _).mpr ⟨?_, hgS⟩
      have hpull : ∀ w ∈ trivialSyzygyModule h, w ∘ τ ∈ trivialSyzygyModule (h ∘ τ) := by
        intro w hw
        rw [trivialSyzygyModule_def] at hw ⊢
        refine Submodule.span_induction ?_ (by simp)
          (fun x y _ _ hx hy ↦ Submodule.add_mem _ hx hy)
          (fun c x _ hx ↦ Submodule.smul_mem _ c hx) hw
        rintro _ (⟨⟨i, j⟩, rfl⟩ | ⟨i, rfl⟩)
        · dsimp only
          have heq : koszulSyzygy h i j ∘ τ = koszulSyzygy (h ∘ τ) (τ.symm i) (τ.symm j) := by
            ext k
            simp only [Function.comp_apply, koszulSyzygy_def, Pi.sub_apply, Pi.single_apply]
            congr 1
            · by_cases hk : k = τ.symm i
              · subst hk; simp
              · have hne : τ k ≠ i := fun h ↦ hk (τ.symm_apply_eq.mpr h.symm).symm
                simp [hk, hne]
            · by_cases hk : k = τ.symm j
              · subst hk; simp
              · have hne : τ k ≠ j := fun h ↦ hk (τ.symm_apply_eq.mpr h.symm).symm
                simp [hk, hne]
          rw [heq]
          exact Submodule.subset_span (Or.inl ⟨(τ.symm i, τ.symm j), rfl⟩)
        · dsimp only
          rw [fieldSyzygy_reindex τ h i]
          exact Submodule.subset_span (Or.inr ⟨τ.symm i, rfl⟩)
      have hcomp : g' ∘ τ = g := by ext k; simp [g']
      exact hcomp ▸ hpull g' hm
    rw [nontrivial_syzygyQuotient_iff]
    exact lt_of_le_of_ne (trivialSyzygySubmodule_le_syzygySubmodule _ _) fun heq ↦
      hg'notM (((mem_trivialSyzygySubmodule_iff h).mp (heq ▸ hg'S)).1)
  refine ⟨himp σ f, fun hnt ↦ himp σ.symm (f ∘ σ) ?_⟩
  have hcomp : (f ∘ σ) ∘ σ.symm = f := by ext j; simp
  rwa [hcomp]

private lemma exists_nontrivial_syzygyQuotient_single {n : ℕ}
    (f : Fin 1 → GradedFieldQuotient (ZMod 2) 2 n)
    (hf : ∀ i, f i ∈ gradedComponent (ZMod 2) 2 n 2) :
    ∃ d ≤ n + 2, Nontrivial (syzygyQuotient f d) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_contra hnone
  push Not at hnone
  let p := f 0
  have hp : p ∈ gradedComponent (ZMod 2) 2 n 2 := hf 0
  let L : ∀ k : ℕ, gradedComponent (ZMod 2) 2 n k →ₗ[ZMod 2]
      gradedComponent (ZMod 2) 2 n (k + 2) := fun k ↦
    { toFun := fun x ↦ ⟨x.1 * p, gradedComponent_mul_mem (ZMod 2) x.2 hp⟩
      map_add' := fun x y ↦ Subtype.ext (add_mul x.1 y.1 p)
      map_smul' := fun c x ↦ Subtype.ext (smul_mul_assoc c x.1 p) }
  let r : ℕ → ℕ := fun k ↦ Module.finrank (ZMod 2) (LinearMap.range (L k))
  have hr_gt : ∀ k : ℕ, n < k + 2 → r k = 0 := fun k hgt ↦ by
    have hfin0 : Module.finrank (ZMod 2) (gradedComponent (ZMod 2) 2 n (k + 2)) = 0 := by
      rw [finrank_gradedComponent_two, Nat.choose_eq_zero_of_lt hgt]
    have hle := Submodule.finrank_le (LinearMap.range (L k))
    dsimp only [r]; omega
  have hker_eq : ∀ k : ℕ, k ≤ n →
      Module.finrank (ZMod 2) (LinearMap.ker (L k)) = if 2 ≤ k then r (k - 2) else 0 := by
    intro k hkn
    have hno := hnone (k + 2) (by omega)
    rw [← not_nontrivial_iff_subsingleton, nontrivial_syzygyQuotient_iff] at hno
    have hno_eq : trivialSyzygySubmodule f (k + 2) = syzygySubmodule f (k + 2) :=
      (lt_or_eq_of_le (trivialSyzygySubmodule_le_syzygySubmodule f (k + 2))).resolve_left hno
    let emb : LinearMap.ker (L k) ≃ₗ[ZMod 2] syzygySubmodule f (k + 2) :=
      { toFun := fun x ↦ ⟨fun _ ↦ x.1.1, (mem_syzygySubmodule_iff f).mpr
          ⟨(mem_homogTupleSubmodule_iff).mpr (Or.inl ⟨by omega, fun _ ↦ x.1.2⟩), by
            rw [Fin.sum_univ_one]
            exact congrArg Subtype.val (LinearMap.mem_ker.mp x.2)⟩⟩
        map_add' := fun x y ↦ by ext; rfl
        map_smul' := fun c x ↦ by ext; rfl
        invFun := fun g ↦
          have hg := (mem_syzygySubmodule_iff f).mp g.2
          have hxdeg : g.1 0 ∈ gradedComponent (ZMod 2) 2 n k := by
            rcases (mem_homogTupleSubmodule_iff).mp hg.1 with ⟨_, hd⟩ | ⟨hlt, _⟩
            · simpa using hd 0
            · omega
          ⟨⟨g.1 0, hxdeg⟩, LinearMap.mem_ker.mpr <| Subtype.ext <| by
            have hev := hg.2; rw [Fin.sum_univ_one] at hev; exact hev⟩
        left_inv := fun x ↦ by ext; rfl
        right_inv := fun g ↦ by ext i; fin_cases i; rfl }
    split_ifs with hk2
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      have him_sub :
          Submodule.comap (gradedComponent (ZMod 2) 2 n (m + 2)).subtype
            ((LinearMap.range (L m)).map
              (gradedComponent (ZMod 2) 2 n (m + 2)).subtype) =
          LinearMap.ker (L (m + 2)) := by
        ext ⟨x, hx⟩
        simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_map,
          LinearMap.mem_range, LinearMap.mem_ker]
        constructor
        · rintro ⟨_, ⟨u, rfl⟩, heq⟩
          dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk] at heq ⊢
          apply Subtype.ext
          change x * p = 0
          rw [← heq, mul_assoc, ← sq, sq_eq_zero_of_mem_gradedComponent_zmod2 (by decide) hp,
            mul_zero]
        · intro hxp
          have hmemS : (fun _ : Fin 1 ↦ x) ∈ syzygySubmodule f (m + 2 + 2) :=
            (emb ⟨⟨x, hx⟩, hxp⟩).2
          have hmemT : (fun _ : Fin 1 ↦ x) ∈ trivialSyzygySubmodule f (m + 2 + 2) :=
            hno_eq.symm ▸ hmemS
          have hproj : (fun _ : Fin 1 ↦ homogProj (ZMod 2) n (m + 2) x) = (fun _ : Fin 1 ↦ x) := by
            ext; exact (homogProj_of_mem_gradedComponent hx).trans (by simp)
          have hspan := tupleHomogProj_mem_homogTrivialSpan hf
            (((mem_trivialSyzygySubmodule_iff f).mp hmemT).1) (m + 2)
          rw [hproj] at hspan
          unfold homogTrivialSpan at hspan
          simp only [hk2, ↓reduceIte, add_tsub_cancel_right] at hspan
          have hex : ∃ a ∈ gradedComponent (ZMod 2) 2 n m, a * p = x := by
            suffices ∀ w ∈ Submodule.span (ZMod 2)
                { v | ∃ a ∈ gradedComponent (ZMod 2) 2 n m,
                  ∃ u ∈ trivialGenSet f, a • u = v },
                ∃ a ∈ gradedComponent (ZMod 2) 2 n m, a * p = w 0 from
              this _ hspan
            intro w hw
            refine Submodule.span_induction ?_ ⟨0, Submodule.zero_mem _, zero_mul p⟩ ?_ ?_ hw
            · rintro _ ⟨a, ha, u, hu, rfl⟩
              rcases hu with ⟨⟨i, j⟩, rfl⟩ | ⟨i, rfl⟩
              · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
                exact ⟨0, Submodule.zero_mem _, by simp [koszulSyzygy_def]⟩
              · rw [Subsingleton.elim i 0]
                refine ⟨a, ha, ?_⟩
                dsimp only
                rw [fieldSyzygy_eq_single f 0
                  (sq_eq_zero_of_mem_gradedComponent_zmod2 (by decide) hp) (by decide)]
                simp [p, smul_eq_mul]
            · rintro w1 w2 _ _ ⟨a1, ha1, hw1⟩ ⟨a2, ha2, hw2⟩
              exact ⟨a1 + a2, Submodule.add_mem _ ha1 ha2, by rw [add_mul, hw1, hw2]; rfl⟩
            · rintro c w1 _ ⟨a1, ha1, hw1⟩
              exact ⟨c • a1, Submodule.smul_mem _ c ha1, by rw [smul_mul_assoc, hw1]; rfl⟩
          rcases hex with ⟨a, ha, hap⟩
          exact ⟨⟨x, hx⟩, ⟨⟨a, ha⟩, Subtype.ext hap⟩, rfl⟩
      rw [← him_sub, Submodule.comap_map_eq_of_injective Subtype.val_injective]
      rfl
    · have hbot := trivialSyzygySubmodule_eq_bot_of_lt_four (by omega : k + 2 < 4) hf
      have hSbot : syzygySubmodule f (k + 2) = ⊥ := hno_eq ▸ hbot
      rw [LinearEquiv.finrank_eq emb, hSbot, finrank_bot]
  have hps : (PowerSeries.mk fun k ↦ (r k : ℤ)) * (1 + PowerSeries.X ^ 2) =
      (1 + PowerSeries.X) ^ n := by
    ext k
    have hlhs : PowerSeries.coeff k ((PowerSeries.mk fun j ↦ (r j : ℤ)) * (1 + PowerSeries.X ^ 2)) =
        if 2 ≤ k then (r k : ℤ) + (r (k - 2) : ℤ) else (r k : ℤ) := by
      rw [mul_add, mul_one, map_add, PowerSeries.coeff_mk]
      by_cases hk2 : 2 ≤ k
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
        simp [PowerSeries.coeff_mul_X_pow]
      · rw [mul_comm, PowerSeries.coeff_X_pow_mul']
        simp [hk2]
    have hrhs : PowerSeries.coeff k ((1 + PowerSeries.X : PowerSeries ℤ) ^ n) =
        (n.choose k : ℤ) :=
      coeff_one_add_X_pow n k
    rw [hlhs, hrhs]
    by_cases hkn : k ≤ n
    · have hrn := LinearMap.finrank_range_add_finrank_ker (L k)
      rw [finrank_gradedComponent_two, hker_eq k hkn] at hrn
      change (if 2 ≤ k then (r k : ℤ) + (r (k - 2) : ℤ) else (r k : ℤ)) = (n.choose k : ℤ)
      split_ifs with hk2
      · simp only [hk2, ↓reduceIte] at hrn
        exact_mod_cast hrn
      · simp only [hk2, ↓reduceIte, add_zero] at hrn
        exact_mod_cast hrn
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkn), Nat.cast_zero]
      have hrk0 : r k = 0 := hr_gt k (by omega)
      split_ifs with hk2
      · have hrk2 : r (k - 2) = 0 := hr_gt (k - 2) (by omega)
        simp [hrk0, hrk2]
      · simp [hrk0]
  exact no_nonneg_powerSeries_mul_one_add_X_sq_pow (n := n) (m := 1) le_rfl
    (H := PowerSeries.mk fun k ↦ (r k : ℤ))
    (fun k ↦ by rw [PowerSeries.coeff_mk]; exact Nat.cast_nonneg _)
    (by rwa [pow_one])

/-- Appending additional homogeneous quadratic equations preserves the existence of a nontrivial
syzygy quotient at degree `d' ≤ d`. -/
theorem exists_nontrivial_syzygyQuotient_append_le {n e u d : ℕ}
    {f : Fin e → GradedFieldQuotient (ZMod 2) 2 n}
    (hf : ∀ i, f i ∈ gradedComponent (ZMod 2) 2 n 2)
    {q : Fin u → GradedFieldQuotient (ZMod 2) 2 n}
    (hq : ∀ j, q j ∈ gradedComponent (ZMod 2) 2 n 2)
    (hnt : Nontrivial (syzygyQuotient f d)) :
    ∃ d' ≤ d, Nontrivial (syzygyQuotient (Fin.append f q) d') := by
  induction u with
  | zero =>
    refine ⟨d, le_rfl, ?_⟩
    let σ : Fin (e + 0) ≃ Fin e := finCongr (Nat.add_zero e)
    have heq : Fin.append f q = f ∘ σ := by
      ext ⟨i, hi⟩
      have hσ : σ ⟨i, hi⟩ = ⟨i, hi⟩ := rfl
      have happ : Fin.append f q ⟨i, hi⟩ = Fin.append f q (Fin.castAdd 0 ⟨i, hi⟩) := rfl
      rw [happ, Fin.append_left, Function.comp_apply, hσ]
    rw [heq]
    exact (nontrivial_syzygyQuotient_reindex σ f).mpr hnt
  | succ u ih =>
    let qInit : Fin u → GradedFieldQuotient (ZMod 2) 2 n := fun j ↦ q j.castSucc
    rcases ih (q := qInit) (fun j ↦ hq j.castSucc) with ⟨d₁, hd₁, hnt₁⟩
    have hf_app : ∀ l : Fin (e + u), Fin.append f qInit l ∈ gradedComponent (ZMod 2) 2 n 2 :=
      fun l ↦ by
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) l
        · simpa using hf i
        · simpa [qInit] using hq j.castSucc
    rcases exists_nontrivial_syzygyQuotient_snoc_le hf_app (hq (Fin.last u)) hnt₁ with
      ⟨d₂, hd₂, hnt₂⟩
    refine ⟨d₂, le_trans hd₂ hd₁, ?_⟩
    let σ : Fin (e + (u + 1)) ≃ Fin (e + u + 1) := finCongr (Nat.add_assoc e u 1).symm
    have heq : Fin.append f q = Fin.snoc (Fin.append f qInit) (q (Fin.last u)) ∘ σ := by
      ext l
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) l
      · simp only [Fin.append_left, Function.comp_apply]
        have hσ : σ (Fin.castAdd (u + 1) a) = (Fin.castAdd u a).castSucc := by ext; simp [σ]
        rw [hσ, Fin.snoc_castSucc, Fin.append_left]
      · refine Fin.lastCases ?_ (fun j ↦ ?_) b
        · simp only [Fin.append_right, Function.comp_apply]
          have hσ : σ (Fin.natAdd e (Fin.last u)) = Fin.last (e + u) := by ext; simp [σ]
          rw [hσ, Fin.snoc_last]
        · simp only [Fin.append_right, Function.comp_apply]
          have hσ : σ (Fin.natAdd e j.castSucc) = (Fin.natAdd e j).castSucc := by ext; simp [σ]
          rw [hσ, Fin.snoc_castSucc, Fin.append_right]
    rw [heq]
    exact (nontrivial_syzygyQuotient_reindex σ _).mpr hnt₂

/-- For every non-empty homogeneous quadratic system `f : Fin m → S₂` (`1 ≤ m`), the set of degrees
with nontrivial syzygy quotient is nonempty and `2 ≤ firstFallDegree f ≤ n + 2`. -/
theorem firstFallDegree_nonempty_and_bounds {n m : ℕ} (hm : 1 ≤ m)
    (f : Fin m → GradedFieldQuotient (ZMod 2) 2 n)
    (hf : ∀ i, f i ∈ gradedComponent (ZMod 2) 2 n 2) :
    { d : ℕ | Nontrivial (syzygyQuotient f d) }.Nonempty ∧
      2 ≤ firstFallDegree f ∧ firstFallDegree f ≤ n + 2 := by
  let fHead : Fin 1 → GradedFieldQuotient (ZMod 2) 2 n := fun _ ↦ f ⟨0, hm⟩
  let fTail : Fin (m - 1) → GradedFieldQuotient (ZMod 2) 2 n := fun j ↦ f ⟨j.1 + 1, by omega⟩
  rcases exists_nontrivial_syzygyQuotient_single fHead (fun _ ↦ hf ⟨0, hm⟩) with ⟨d₀, hd₀, hnt₀⟩
  rcases exists_nontrivial_syzygyQuotient_append_le (f := fHead) (q := fTail)
      (fun _ ↦ hf ⟨0, hm⟩) (fun j ↦ hf ⟨j.1 + 1, by omega⟩) hnt₀ with ⟨d₁, hd₁, hnt₁⟩
  let σ : Fin m ≃ Fin (1 + (m - 1)) := finCongr (by omega)
  have heq : f = Fin.append fHead fTail ∘ σ := by
    ext ⟨k, hk⟩
    cases k with
    | zero =>
      have hσ : σ ⟨0, hk⟩ = Fin.castAdd (m - 1) 0 := by ext; simp [σ]
      rw [Function.comp_apply, hσ, Fin.append_left]
    | succ k =>
      have hσ : σ ⟨k + 1, hk⟩ = Fin.natAdd 1 ⟨k, by omega⟩ := by ext; simp [σ]; omega
      rw [Function.comp_apply, hσ, Fin.append_right]
  have hnt_f : Nontrivial (syzygyQuotient f d₁) := by
    rw [heq]; exact (nontrivial_syzygyQuotient_reindex σ _).mpr hnt₁
  refine ⟨⟨d₁, hnt_f⟩, ?_, ?_⟩
  · rw [firstFallDegree_def]
    refine le_csInf ⟨d₁, hnt_f⟩ fun d hd ↦ ?_
    by_contra hlt
    exact syzygyQuotient_not_nontrivial_of_lt_two (Nat.lt_of_not_ge hlt) f hd
  · rw [firstFallDegree_def]
    exact le_trans (Nat.sInf_le hnt_f) (le_trans hd₁ hd₀)

/-- Monotonicity of first fall degree (`main.tex:525`): adjoining any `u` homogeneous quadratic
equations `q` to a non-empty homogeneous quadratic system `f` satisfies
`d_fall(f ++ q) ≤ d_fall(f)`. -/
theorem firstFallDegree_append_le {n e u : ℕ} (he : 1 ≤ e)
    (f : Fin e → GradedFieldQuotient (ZMod 2) 2 n)
    (hf : ∀ i, f i ∈ gradedComponent (ZMod 2) 2 n 2)
    (q : Fin u → GradedFieldQuotient (ZMod 2) 2 n)
    (hq : ∀ j, q j ∈ gradedComponent (ZMod 2) 2 n 2) :
    firstFallDegree (Fin.append f q) ≤ firstFallDegree f := by
  have hne := (firstFallDegree_nonempty_and_bounds he f hf).1
  have hmem : Nontrivial (syzygyQuotient f (firstFallDegree f)) := by
    rw [firstFallDegree_def]; exact Nat.sInf_mem hne
  rcases exists_nontrivial_syzygyQuotient_append_le hf hq hmem with ⟨d', hd', hnt'⟩
  rw [firstFallDegree_def]
  exact le_trans (Nat.sInf_le hnt') hd'

/-- Strict inequality witness (`main.tex:529`): on `n = 4, v = 2`, the homogeneous OV equation
`f = ![x₀ x₂ + x₁ x₃]` has `firstFallDegree f = 4`, whereas adjoining `q = ![x₂ x₃]` drops the
first fall degree strictly to `firstFallDegree (Fin.append f q) = 3 < 4`. -/
theorem exists_mixed_firstFallDegree_lt_ov :
    ∃ (f : Fin 1 → GradedFieldQuotient (ZMod 2) 2 4)
      (q : Fin 1 → GradedFieldQuotient (ZMod 2) 2 4),
      (∀ i, f i ∈ oilUpToSubmodule (ZMod 2) 4 2 2 1) ∧
      (∀ j, q j ∈ gradedComponent (ZMod 2) 2 4 2) ∧
      firstFallDegree (Fin.append f q) < firstFallDegree f := by
  let s02 : Finset (Fin 4) := {0, 2}
  let s13 : Finset (Fin 4) := {1, 3}
  let s23 : Finset (Fin 4) := {2, 3}
  let f : Fin 1 → GradedFieldQuotient (ZMod 2) 2 4 :=
    fun _ ↦ sqfreeMonomial (ZMod 2) s02 + sqfreeMonomial (ZMod 2) s13
  let q : Fin 1 → GradedFieldQuotient (ZMod 2) 2 4 :=
    fun _ ↦ sqfreeMonomial (ZMod 2) s23
  have hs02_ov : s02 ∈ monomialSetUpToOil 4 2 2 1 := by decide
  have hs13_ov : s13 ∈ monomialSetUpToOil 4 2 2 1 := by decide
  have hs23_card : s23.card = 2 := by decide
  have hf_ov : ∀ i, f i ∈ oilUpToSubmodule (ZMod 2) 4 2 2 1 := fun _ ↦
    Submodule.add_mem _ (Submodule.subset_span ⟨s02, hs02_ov, rfl⟩)
      (Submodule.subset_span ⟨s13, hs13_ov, rfl⟩)
  have hf_deg : ∀ i, f i ∈ gradedComponent (ZMod 2) 2 4 2 := fun i ↦
    oilUpToSubmodule_le_gradedComponent (ZMod 2) 4 2 2 1 (hf_ov i)
  have hq_deg : ∀ j, q j ∈ gradedComponent (ZMod 2) 2 4 2 := fun _ ↦ by
    have hmem := sqfreeMonomial_mem_gradedComponent (ZMod 2) s23
    rwa [hs23_card] at hmem
  refine ⟨f, q, hf_ov, hq_deg, ?_⟩
  have hmix3 : Nontrivial (syzygyQuotient (Fin.append f q) 3) := by
    let g : Fin (1 + 1) → GradedFieldQuotient (ZMod 2) 2 4 :=
      Fin.append (fun _ : Fin 1 ↦ sqfreeMonomial (ZMod 2) ({3} : Finset (Fin 4)))
        (fun _ : Fin 1 ↦ sqfreeMonomial (ZMod 2) ({0} : Finset (Fin 4)))
    have hgS : g ∈ syzygySubmodule (Fin.append f q) 3 := by
      rw [mem_syzygySubmodule_iff]
      refine ⟨(mem_homogTupleSubmodule_iff).mpr (Or.inl ⟨by decide,
        Fin.addCases (motive := fun l ↦ g l ∈ gradedComponent (ZMod 2) 2 4 (3 - 2))
          (fun i ↦ by
            rw [show g (Fin.castAdd 1 i) = _ from Fin.append_left _ _ i]
            simpa using sqfreeMonomial_mem_gradedComponent (ZMod 2) ({3} : Finset (Fin 4)))
          (fun j ↦ by
            rw [show g (Fin.natAdd 1 j) = _ from Fin.append_right _ _ j]
            simpa using sqfreeMonomial_mem_gradedComponent (ZMod 2) ({0} : Finset (Fin 4)))⟩),
        ?_⟩
      rw [Fin.sum_univ_two]
      change g (Fin.castAdd 1 0) * Fin.append f q (Fin.castAdd 1 0) +
        g (Fin.natAdd 1 0) * Fin.append f q (Fin.natAdd 1 0) = 0
      simp only [g, Fin.append_left, Fin.append_right, f, q, mul_add, sqfreeMonomial_mul]
      have hd1 : Disjoint ({3} : Finset (Fin 4)) s02 := by decide
      have hd2 : ¬ Disjoint ({3} : Finset (Fin 4)) s13 := by decide
      have hd3 : Disjoint ({0} : Finset (Fin 4)) s23 := by decide
      have hu : ({3} : Finset (Fin 4)) ∪ s02 = ({0} : Finset (Fin 4)) ∪ s23 := by decide
      simp only [hd1, hd2, hd3, ↓reduceIte, add_zero, hu]
      have hchar : ∀ x : GradedFieldQuotient (ZMod 2) 2 4, x + x = 0 := fun x ↦ by
        calc x + x = x - x := by rw [sub_eq_add_neg, sqfree_char2_neg]
          _ = 0 := sub_self x
      exact hchar _
    have hg_ne : g ≠ 0 := by
      intro h0
      have hc := congrArg (fun u ↦ sqfreeEquiv (ZMod 2) 4 (u (Fin.castAdd 1 0)) {3}) h0
      dsimp only [g] at hc
      rw [Fin.append_left, sqfreeEquiv_apply, sqfreeCoordLinear_sqfreeMonomial] at hc
      simp at hc
    have hbot := trivialSyzygySubmodule_eq_bot_of_lt_four (by decide : 3 < 4)
      (f := Fin.append f q)
      (Fin.addCases (motive := fun l ↦ Fin.append f q l ∈ gradedComponent (ZMod 2) 2 4 2)
        (fun i ↦ by rw [Fin.append_left]; exact hf_deg i)
        (fun j ↦ by rw [Fin.append_right]; exact hq_deg j))
    rw [nontrivial_syzygyQuotient_iff, hbot, bot_lt_iff_ne_bot]
    intro hSbot
    rw [hSbot, Submodule.mem_bot] at hgS
    exact hg_ne hgS
  have hmix_le : firstFallDegree (Fin.append f q) ≤ 3 := by
    rw [firstFallDegree_def]; exact Nat.sInf_le hmix3
  have hf_ge4 : 4 ≤ firstFallDegree f := by
    rw [firstFallDegree_def]
    refine le_csInf (firstFallDegree_nonempty_and_bounds le_rfl f hf_deg).1 fun d hd ↦ ?_
    by_contra hlt4
    have hd_ge2 : 2 ≤ d := by
      by_contra hlt2
      exact syzygyQuotient_not_nontrivial_of_lt_two (Nat.lt_of_not_ge hlt2) f hd
    rcases IsConcreteLE.exists_of_lt ((nontrivial_syzygyQuotient_iff f d).mp hd) with
      ⟨g, hgS, hgnotT⟩
    rcases (mem_syzygySubmodule_iff f).mp hgS with ⟨hgH, hgeval⟩
    rw [Fin.sum_univ_one] at hgeval
    have hgdeg : g 0 ∈ gradedComponent (ZMod 2) 2 4 (d - 2) := by
      rcases (mem_homogTupleSubmodule_iff).mp hgH with ⟨_, hgd⟩ | ⟨hlt, _⟩
      · exact hgd 0
      · omega
    have hg0 : g = 0 := by
      interval_cases d
      · rcases (mem_gradedComponent_zero_iff (ZMod 2)).mp hgdeg with ⟨c, hgc⟩
        have hc0 : c = 0 := by
          have hmul : (algebraMap (ZMod 2) _ c) * f 0 = c • f 0 := Algebra.smul_def c (f 0) |>.symm
          rw [← hgc, hmul] at hgeval
          have hcoord := congrArg (fun x ↦ sqfreeEquiv (ZMod 2) 4 x s02) hgeval
          have hne : s13 ≠ s02 := by decide
          simpa [f, sqfreeCoordLinear_sqfreeMonomial, hne] using hcoord
        ext i; fin_cases i; simp [← hgc, hc0]
      · set c : Fin 4 → ZMod 2 := fun j ↦ sqfreeEquiv (ZMod 2) 4 (g 0) {j}
        have hrepr : g 0 = ∑ j : Fin 4, c j • sqfreeMonomial (ZMod 2) {j} := by
          have hall : g 0 = ∑ s : Finset (Fin 4),
              sqfreeEquiv (ZMod 2) 4 (g 0) s • sqfreeMonomial (ZMod 2) s := by
            rw [← sqfreeEquiv_symm_apply]
            exact ((sqfreeEquiv (ZMod 2) 4).symm_apply_apply (g 0)).symm
          rw [hall, ← Finset.sum_image (f := fun s ↦ sqfreeEquiv (ZMod 2) 4 (g 0) s •
            sqfreeMonomial (ZMod 2) s) (fun a _ b _ hab ↦ Finset.singleton_injective hab)]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun s _ hsnot ↦ ?_
          have hne1 : s.card ≠ 1 := fun hs1 ↦ by
            rcases Finset.card_eq_one.mp hs1 with ⟨j, rfl⟩
            exact hsnot (Finset.mem_image_of_mem _ (Finset.mem_univ j))
          rw [sqfreeEquiv_apply, (mem_gradedComponent_two_iff (ZMod 2)).mp hgdeg s hne1, zero_smul]
        let m4 := sqfreeMonomial (ZMod 2) (n := 4)
        have hexp : g 0 * f 0 =
            c 0 • m4 {0, 1, 3} + c 1 • m4 {0, 1, 2} + c 2 • m4 {1, 2, 3} + c 3 • m4 {0, 2, 3} := by
          rw [hrepr, Fin.sum_univ_four]
          simp only [f, m4, add_mul, mul_add, smul_mul_assoc, sqfreeMonomial_mul, s02, s13,
            (by decide : ¬ Disjoint ({0} : Finset (Fin 4)) {0, 2}),
            (by decide : Disjoint ({0} : Finset (Fin 4)) {1, 3}),
            (by decide : ({0} : Finset (Fin 4)) ∪ {1, 3} = {0, 1, 3}),
            (by decide : Disjoint ({1} : Finset (Fin 4)) {0, 2}),
            (by decide : ¬ Disjoint ({1} : Finset (Fin 4)) {1, 3}),
            (by decide : ({1} : Finset (Fin 4)) ∪ {0, 2} = {0, 1, 2}),
            (by decide : ¬ Disjoint ({2} : Finset (Fin 4)) {0, 2}),
            (by decide : Disjoint ({2} : Finset (Fin 4)) {1, 3}),
            (by decide : ({2} : Finset (Fin 4)) ∪ {1, 3} = {1, 2, 3}),
            (by decide : Disjoint ({3} : Finset (Fin 4)) {0, 2}),
            (by decide : ¬ Disjoint ({3} : Finset (Fin 4)) {1, 3}),
            (by decide : ({3} : Finset (Fin 4)) ∪ {0, 2} = {0, 2, 3}),
            ↓reduceIte, smul_zero, add_zero, zero_add]
          abel
        rw [hexp] at hgeval
        have hcoord : ∀ t : Finset (Fin 4),
            c 0 * (if ({0, 1, 3} : Finset (Fin 4)) = t then 1 else 0) +
              c 1 * (if ({0, 1, 2} : Finset (Fin 4)) = t then 1 else 0) +
              c 2 * (if ({1, 2, 3} : Finset (Fin 4)) = t then 1 else 0) +
              c 3 * (if ({0, 2, 3} : Finset (Fin 4)) = t then 1 else 0) = 0 := fun t ↦ by
          simpa [m4, sqfreeCoordLinear_sqfreeMonomial] using
            congrArg (fun x ↦ sqfreeCoordLinear (ZMod 2) 4 x t) hgeval
        have hc0 : c 0 = 0 := by
          simpa [(by decide : ({0, 1, 2} : Finset (Fin 4)) ≠ {0, 1, 3}),
            (by decide : ({1, 2, 3} : Finset (Fin 4)) ≠ {0, 1, 3}),
            (by decide : ({0, 2, 3} : Finset (Fin 4)) ≠ {0, 1, 3})] using hcoord {0, 1, 3}
        have hc1 : c 1 = 0 := by
          simpa [(by decide : ({0, 1, 3} : Finset (Fin 4)) ≠ {0, 1, 2}),
            (by decide : ({1, 2, 3} : Finset (Fin 4)) ≠ {0, 1, 2}),
            (by decide : ({0, 2, 3} : Finset (Fin 4)) ≠ {0, 1, 2})] using hcoord {0, 1, 2}
        have hc2 : c 2 = 0 := by
          simpa [(by decide : ({0, 1, 3} : Finset (Fin 4)) ≠ {1, 2, 3}),
            (by decide : ({0, 1, 2} : Finset (Fin 4)) ≠ {1, 2, 3}),
            (by decide : ({0, 2, 3} : Finset (Fin 4)) ≠ {1, 2, 3})] using hcoord {1, 2, 3}
        have hc3 : c 3 = 0 := by
          simpa [(by decide : ({0, 1, 3} : Finset (Fin 4)) ≠ {0, 2, 3}),
            (by decide : ({0, 1, 2} : Finset (Fin 4)) ≠ {0, 2, 3}),
            (by decide : ({1, 2, 3} : Finset (Fin 4)) ≠ {0, 2, 3})] using hcoord {0, 2, 3}
        ext i; rw [Subsingleton.elim i 0, Pi.zero_apply, hrepr, Fin.sum_univ_four,
          hc0, hc1, hc2, hc3]; simp
    exact hgnotT (hg0 ▸ Submodule.zero_mem _)
  omega

end FirstFallProperties

end Papers.arxiv_2405_08375

end
