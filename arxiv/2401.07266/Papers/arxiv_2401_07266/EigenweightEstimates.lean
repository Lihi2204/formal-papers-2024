module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Byrne, Dheer Noal Desai, Michael Tait,
   "A general theorem in spectral extremal graph theory", arXiv:2401.07266,
   https://arxiv.org/abs/2401.07266. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07266.CommonFeaturesFinish
public import Papers.arxiv_2401_07266.EdgeExtremalStructure

/-!
# Refined Eigenweight Estimates, Clique Left Part, and Join Perturbation Bounds

Section 2.3 (`\label{subsection eigenweights}`, `main2.tex` lines 403–432) and the structural and
Rayleigh-perturbation foundations of Section 2.4 (`\label{subsection proof}`, lines 433–457 and
483–486) of Byrne, Desai, and Tait, *A general theorem in spectral extremal graph theory*
(`arXiv:2401.07266`, `main2.tex`):

1. **Section 2.3 eigenweight bounds**: Lemma 2.13 (`eigenweight_le_div_sub`), Lemma 2.14
   (`eigenweight_le_mul_inv_add`), and Lemma 2.15 (`eigenweight_sum_sdiff_ge`,
   `eigenweight_mem_ge`, `eigenweight_notMem_ge`, `eigenweight_lower_bounds`).
2. **Lemma 2.16 (`\label{Lemma SPEX L' clique}`)**: `isClique_spex_left_part` proving that `L'`
   induces a clique in every sufficiently large `G` satisfying `IsGraphInSPEX ℱ G` across Cases
   (b)–(f) of Theorem 1.1.
3. **Equation (2) (`\label{eigenweight small terms refined}`) and join decomposition**:
   `eigenweight_eq_one_of_isClique`, `eigenweight_ge_div_of_isClique`, `perron_bounds_of_join_top`,
   and `eventually_spexFamily_iso_join_top`.
4. **Rayleigh comparison lemmas on `K_k + Y`**: `card_edgeFinset_sub_le_of_join_spectral_ge`
   (Case (e) edge-deficit bound) and `adjSpectralRadius_join_lt_of_edgeEditDist_le` (strict
   spectral increase under bounded edge edits with net edge gain, `main2.tex` lines 485–486).

## Main declarations

- `Papers.«arxiv-2401.07266».eigenweight_le_div_sub` (Lemma 2.13)
- `Papers.«arxiv-2401.07266».eigenweight_le_mul_inv_add` (Lemma 2.14)
- `Papers.«arxiv-2401.07266».eigenweight_lower_bounds` (Lemma 2.15)
- `Papers.«arxiv-2401.07266».isClique_spex_left_part` (Lemma 2.16)
- `Papers.«arxiv-2401.07266».eigenweight_eq_one_of_isClique`,
  `Papers.«arxiv-2401.07266».eigenweight_ge_div_of_isClique` (Equation (2))
- `Papers.«arxiv-2401.07266».eventually_spexFamily_iso_join_top`
- `Papers.«arxiv-2401.07266».card_edgeFinset_sub_le_of_join_spectral_ge`
- `Papers.«arxiv-2401.07266».adjSpectralRadius_join_lt_of_edgeEditDist_le`

## Source correspondence

Corresponds to `main2.tex`, Section 2.3 (`\label{lemma: first
eigenweight estimate}`, `\label{eigenweight upper bound}`, `\label{eigenweight lower bound 1}`,
lines 403–432) and Section 2.4 (`\label{Lemma SPEX L' clique}`, `\label{eigenweight small terms
refined}`, lines 433–457 and 483–486).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2401_07266

open Finset SimpleGraph
open scoped Matrix

/-! ### 1. Section 2.3: Eigenweight Estimates (Lemmas 2.13–2.15) -/

private lemma neighborFinset_split_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L' : Finset V) (v : V) (x : V → ℝ) :
    ∑ u ∈ G.neighborFinset v, x u =
      (∑ u ∈ G.neighborFinset v ∩ L', x u) +
        ∑ u ∈ G.neighborFinset v ∩ (Finset.univ \ L'), x u := by
  have hunion : (G.neighborFinset v ∩ L') ∪ (G.neighborFinset v ∩ (Finset.univ \ L')) =
      G.neighborFinset v := by
    ext u
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  have hdisj : Disjoint (G.neighborFinset v ∩ L') (G.neighborFinset v ∩ (Finset.univ \ L')) :=
    Finset.disjoint_left.mpr fun u hu1 hu2 ↦
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu2).2).2 (Finset.mem_inter.mp hu1).2
  rw [← Finset.sum_union hdisj, hunion]

/-- **Lemma 2.13 (`\label{lemma: first eigenweight estimate}`, `main2.tex` lines 407–411)**:
if `G.adjMatrix ℝ *ᵥ x = r • x` with `0 ≤ x ≤ 1`, `L'.card = k`, `(m : ℝ) < r`, and every
`w ∉ L'` has at most `m` neighbors in `Finset.univ \ L'`, then `x v ≤ k / (r - m)` for every
`v ∉ L'`. -/
theorem eigenweight_le_div_sub {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ} {r : ℝ}
    (_hx_nn : ∀ u, 0 ≤ x u) (hx_le : ∀ u, x u ≤ 1)
    (heig : G.adjMatrix ℝ *ᵥ x = r • x) {L' : Finset V} {k m : ℕ}
    (hL'_card : L'.card = k) (hmr : (m : ℝ) < r)
    (hdeg : ∀ w ∉ L', (G.neighborFinset w ∩ (Finset.univ \ L')).card ≤ m)
    {v : V} (hv : v ∉ L') :
    x v ≤ (k : ℝ) / (r - (m : ℝ)) := by
  set R : Finset V := Finset.univ \ L'
  have hvR : v ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
  obtain ⟨v₀, hv₀R, hv₀_max⟩ := Finset.exists_mem_eq_sup' ⟨v, hvR⟩ x
  have hle_v₀ : ∀ w ∈ R, x w ≤ x v₀ := fun w hw ↦ hv₀_max ▸ Finset.le_sup' x hw
  have hv₀_not : v₀ ∉ L' := (Finset.mem_sdiff.mp hv₀R).2
  have hrow := sum_neighborFinset_eq_mul_of_eigenvector heig v₀
  rw [neighborFinset_split_sum G L' v₀ x] at hrow
  have hsumL : ∑ u ∈ G.neighborFinset v₀ ∩ L', x u ≤ (k : ℝ) := by
    calc ∑ u ∈ G.neighborFinset v₀ ∩ L', x u
        ≤ ∑ _u ∈ G.neighborFinset v₀ ∩ L', (1 : ℝ) := Finset.sum_le_sum fun u _ ↦ hx_le u
      _ = ((G.neighborFinset v₀ ∩ L').card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (L'.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
      _ = (k : ℝ) := by rw [hL'_card]
  have hsumR : ∑ u ∈ G.neighborFinset v₀ ∩ R, x u ≤ (m : ℝ) * x v₀ := by
    have hv₀_nn : 0 ≤ x v₀ := (_hx_nn v).trans (hle_v₀ v hvR)
    calc ∑ u ∈ G.neighborFinset v₀ ∩ R, x u
        ≤ ∑ _u ∈ G.neighborFinset v₀ ∩ R, x v₀ :=
          Finset.sum_le_sum fun u hu ↦ hle_v₀ u (Finset.mem_inter.mp hu).2
      _ = ((G.neighborFinset v₀ ∩ R).card : ℝ) * x v₀ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) * x v₀ :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hdeg v₀ hv₀_not)) hv₀_nn
  have hsub_pos : 0 < r - (m : ℝ) := sub_pos.mpr hmr
  have hv₀_bound : x v₀ ≤ (k : ℝ) / (r - (m : ℝ)) := by
    rw [le_div_iff₀ hsub_pos]
    linarith
  exact (hle_v₀ v hvR).trans hv₀_bound

/-- **Lemma 2.14 (`\label{eigenweight upper bound}`, `main2.tex` lines 413–419)**:
under the hypotheses of Lemma 2.13 with `0 < r` and `(m : ℝ) < r`, every `v : V` (in particular
every `v ∉ L'`) satisfies `x v ≤ k * (1 / r + d_R(v) / (r * (r - m)))`, where
`d_R(v) = (G.neighborFinset v ∩ (Finset.univ \ L')).card`. -/
theorem eigenweight_le_mul_inv_add {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ} {r : ℝ}
    (hx_nn : ∀ u, 0 ≤ x u) (hx_le : ∀ u, x u ≤ 1)
    (heig : G.adjMatrix ℝ *ᵥ x = r • x) {L' : Finset V} {k m : ℕ}
    (hL'_card : L'.card = k) (hr : 0 < r) (hmr : (m : ℝ) < r)
    (hdeg : ∀ w ∉ L', (G.neighborFinset w ∩ (Finset.univ \ L')).card ≤ m)
    (v : V) :
    x v ≤ (k : ℝ) * (1 / r +
      ((G.neighborFinset v ∩ (Finset.univ \ L')).card : ℝ) / (r * (r - (m : ℝ)))) := by
  set R : Finset V := Finset.univ \ L'
  have hrow := sum_neighborFinset_eq_mul_of_eigenvector heig v
  rw [neighborFinset_split_sum G L' v x] at hrow
  have hsumL : ∑ u ∈ G.neighborFinset v ∩ L', x u ≤ (k : ℝ) := by
    calc ∑ u ∈ G.neighborFinset v ∩ L', x u
        ≤ ∑ _u ∈ G.neighborFinset v ∩ L', (1 : ℝ) := Finset.sum_le_sum fun u _ ↦ hx_le u
      _ = ((G.neighborFinset v ∩ L').card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (L'.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
      _ = (k : ℝ) := by rw [hL'_card]
  have hsumR : ∑ u ∈ G.neighborFinset v ∩ R, x u ≤
      ((G.neighborFinset v ∩ R).card : ℝ) * ((k : ℝ) / (r - (m : ℝ))) := by
    calc ∑ u ∈ G.neighborFinset v ∩ R, x u
        ≤ ∑ _u ∈ G.neighborFinset v ∩ R, (k : ℝ) / (r - (m : ℝ)) :=
          Finset.sum_le_sum fun u hu ↦ eigenweight_le_div_sub hx_nn hx_le heig hL'_card hmr hdeg
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).2).2
      _ = ((G.neighborFinset v ∩ R).card : ℝ) * ((k : ℝ) / (r - (m : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hsub_pos : 0 < r - (m : ℝ) := sub_pos.mpr hmr
  have hmul : r * x v ≤ (k : ℝ) +
      ((G.neighborFinset v ∩ R).card : ℝ) * ((k : ℝ) / (r - (m : ℝ))) := by linarith
  have hdiv : x v ≤ ((k : ℝ) +
      ((G.neighborFinset v ∩ R).card : ℝ) * ((k : ℝ) / (r - (m : ℝ)))) / r :=
    (le_div_iff₀ hr).mpr (by linarith)
  refine hdiv.trans_eq ?_
  field_simp [hr.ne', hsub_pos.ne']

/-- First step of Lemma 2.15 (`main2.tex` line 425): `r - k ≤ ∑ v ∈ Finset.univ \ L', x v` when
`z ∈ L'` satisfies `x z = 1`. -/
theorem eigenweight_sum_sdiff_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ} {r : ℝ}
    (hx_nn : ∀ u, 0 ≤ x u) (hx_le : ∀ u, x u ≤ 1)
    (heig : G.adjMatrix ℝ *ᵥ x = r • x) {L' : Finset V} {k : ℕ}
    (hL'_card : L'.card = k) {z : V} (_hz : z ∈ L') (hxz : x z = 1) :
    r - (k : ℝ) ≤ ∑ v ∈ Finset.univ \ L', x v := by
  have hrow := sum_neighborFinset_eq_mul_of_eigenvector heig z
  rw [hxz, mul_one, neighborFinset_split_sum G L' z x] at hrow
  have hsumL : ∑ u ∈ G.neighborFinset z ∩ L', x u ≤ (k : ℝ) := by
    calc ∑ u ∈ G.neighborFinset z ∩ L', x u
        ≤ ∑ _u ∈ G.neighborFinset z ∩ L', (1 : ℝ) := Finset.sum_le_sum fun u _ ↦ hx_le u
      _ = ((G.neighborFinset z ∩ L').card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (L'.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
      _ = (k : ℝ) := by rw [hL'_card]
  have hsumR : ∑ u ∈ G.neighborFinset z ∩ (Finset.univ \ L'), x u ≤
      ∑ v ∈ Finset.univ \ L', x v :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun u _ _ ↦ hx_nn u
  linarith

/-- Second step of Lemma 2.15 (`main2.tex` line 427): for every `w ∈ L'`,
`1 - k / r ≤ x w` when `L'` is completely joined to `Finset.univ \ L'`. -/
theorem eigenweight_mem_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ} {r : ℝ}
    (hx_nn : ∀ u, 0 ≤ x u) (hx_le : ∀ u, x u ≤ 1)
    (heig : G.adjMatrix ℝ *ᵥ x = r • x) {L' : Finset V} {k : ℕ}
    (hL'_card : L'.card = k) (hr : 0 < r) {z : V} (hz : z ∈ L') (hxz : x z = 1)
    (hadj : ∀ u ∈ L', ∀ w ∉ L', G.Adj u w) {w : V} (hw : w ∈ L') :
    1 - (k : ℝ) / r ≤ x w := by
  classical
  have hsub : Finset.univ \ L' ⊆ G.neighborFinset w := fun v hv ↦
    (mem_neighborFinset G w v).mpr (hadj w hw v (Finset.mem_sdiff.mp hv).2)
  have hrow := sum_neighborFinset_eq_mul_of_eigenvector heig w
  have hge1 := eigenweight_sum_sdiff_ge hx_nn hx_le heig hL'_card hz hxz
  have hge2 : ∑ v ∈ Finset.univ \ L', x v ≤ r * x w :=
    hrow ▸ Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦ hx_nn u
  have hdiv : (r - (k : ℝ)) / r ≤ x w := (div_le_iff₀ hr).mpr (by linarith)
  rwa [sub_div, div_self hr.ne'] at hdiv

/-- Third step of Lemma 2.15 (`main2.tex` line 429): for every `v ∉ L'`,
`k / r - k ^ 2 / r ^ 2 ≤ x v` when `L'` is completely joined to `Finset.univ \ L'`. -/
theorem eigenweight_notMem_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ} {r : ℝ}
    (hx_nn : ∀ u, 0 ≤ x u) (hx_le : ∀ u, x u ≤ 1)
    (heig : G.adjMatrix ℝ *ᵥ x = r • x) {L' : Finset V} {k : ℕ}
    (hL'_card : L'.card = k) (hr : 0 < r) {z : V} (hz : z ∈ L') (hxz : x z = 1)
    (hadj : ∀ u ∈ L', ∀ w ∉ L', G.Adj u w) {v : V} (hv : v ∉ L') :
    (k : ℝ) / r - (k : ℝ) ^ 2 / r ^ 2 ≤ x v := by
  classical
  have hsub : L' ⊆ G.neighborFinset v := fun w hw ↦
    (mem_neighborFinset G v w).mpr (hadj w hw v hv).symm
  have hrow := sum_neighborFinset_eq_mul_of_eigenvector heig v
  have hsumL : (k : ℝ) * (1 - (k : ℝ) / r) ≤ ∑ w ∈ L', x w := by
    calc (k : ℝ) * (1 - (k : ℝ) / r)
        = ∑ _w ∈ L', (1 - (k : ℝ) / r) := by rw [Finset.sum_const, hL'_card, nsmul_eq_mul]
      _ ≤ ∑ w ∈ L', x w := Finset.sum_le_sum fun w hw ↦
          eigenweight_mem_ge hx_nn hx_le heig hL'_card hr hz hxz hadj hw
  have hge : (k : ℝ) * (1 - (k : ℝ) / r) ≤ r * x v :=
    hsumL.trans (hrow ▸ Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦ hx_nn u)
  have hdiv : (k : ℝ) * (1 - (k : ℝ) / r) / r ≤ x v := (div_le_iff₀ hr).mpr (by linarith)
  refine le_trans ?_ hdiv
  exact le_of_eq (by field_simp [hr.ne'])

/-- **Lemma 2.15 (`\label{eigenweight lower bound 1}`, `main2.tex` lines 421–430)**:
combined lower bounds on `∑_{v ∉ L'} x_v`, `x_w` (`w ∈ L'`), and `x_v` (`v ∉ L'`). -/
theorem eigenweight_lower_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ} {r : ℝ}
    (hx_nn : ∀ u, 0 ≤ x u) (hx_le : ∀ u, x u ≤ 1)
    (heig : G.adjMatrix ℝ *ᵥ x = r • x) {L' : Finset V} {k : ℕ}
    (hL'_card : L'.card = k) (hr : 0 < r) {z : V} (hz : z ∈ L') (hxz : x z = 1)
    (hadj : ∀ u ∈ L', ∀ w ∉ L', G.Adj u w) :
    r - (k : ℝ) ≤ ∑ v ∈ Finset.univ \ L', x v ∧
      (∀ w ∈ L', 1 - (k : ℝ) / r ≤ x w) ∧
      (∀ v ∉ L', (k : ℝ) / r - (k : ℝ) ^ 2 / r ^ 2 ≤ x v) :=
  ⟨eigenweight_sum_sdiff_ge hx_nn hx_le heig hL'_card hz hxz,
    fun _ hw ↦ eigenweight_mem_ge hx_nn hx_le heig hL'_card hr hz hxz hadj hw,
    fun _ hv ↦ eigenweight_notMem_ge hx_nn hx_le heig hL'_card hr hz hxz hadj hv⟩

/-! ### 2. Join Quadratic-Form Decomposition and Lemma 2.16 (`\label{Lemma SPEX L' clique}`) -/

private def joinIsoCongr' {A₁ B₁ A₂ B₂ : Type*} {G₁ : SimpleGraph A₁} {H₁ : SimpleGraph B₁}
    {G₂ : SimpleGraph A₂} {H₂ : SimpleGraph B₂} (eA : G₁ ≃g G₂) (eB : H₁ ≃g H₂) :
    G₁.join H₁ ≃g G₂.join H₂ where
  toEquiv := eA.toEquiv.sumCongr eB.toEquiv
  map_rel_iff' := by
    rintro (a | b) (a' | b')
    · exact eA.map_rel_iff
    · simp
    · simp
    · exact eB.map_rel_iff

private lemma eigenvector_comp_iso {V W : Type*} [Fintype V] [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
    (φ : H ≃g G) {x : V → ℝ} {r : ℝ} (heig : G.adjMatrix ℝ *ᵥ x = r • x) :
    H.adjMatrix ℝ *ᵥ (x ∘ φ) = r • (x ∘ φ) := by
  ext w
  simp only [adjMatrix_mulVec_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  rw [← sum_neighborFinset_eq_mul_of_eigenvector heig (φ w)]
  refine Finset.sum_bij (fun u _ ↦ φ u) (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ φ.injective h)
    (fun v hv ↦ ⟨φ.symm v, ?_, φ.apply_symm_apply v⟩) (fun _ _ ↦ rfl)
  · exact (mem_neighborFinset G _ _).mpr (φ.map_rel_iff.mpr ((mem_neighborFinset H w u).mp hu))
  · rw [mem_neighborFinset, ← φ.map_rel_iff, φ.apply_symm_apply]
    exact (mem_neighborFinset G (φ w) v).mp hv

private lemma dotProduct_join_sub_join_mulVec {A B : Type*} [Fintype A] [Fintype B]
    (G₁ G₂ : SimpleGraph A) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (H₁ H₂ : SimpleGraph B) [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (x : A ⊕ B → ℝ) :
    x ⬝ᵥ (((G₂.join H₂).adjMatrix ℝ - (G₁.join H₁).adjMatrix ℝ) *ᵥ x) =
      (x ∘ Sum.inl) ⬝ᵥ ((G₂.adjMatrix ℝ - G₁.adjMatrix ℝ) *ᵥ (x ∘ Sum.inl)) +
        (x ∘ Sum.inr) ⬝ᵥ ((H₂.adjMatrix ℝ - H₁.adjMatrix ℝ) *ᵥ (x ∘ Sum.inr)) := by
  rw [dotProduct_adjMatrix_sub_mulVec (G₁.join H₁) (G₂.join H₂) x x,
    dotProduct_adjMatrix_sub_mulVec G₁ G₂ (x ∘ Sum.inl) (x ∘ Sum.inl),
    dotProduct_adjMatrix_sub_mulVec H₁ H₂ (x ∘ Sum.inr) (x ∘ Sum.inr)]
  rw [Fintype.sum_sum_type]
  simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
  simp only [join_adj_inl, join_adj_inr, join_adj_inl_inr, join_adj_inr_inl, ↓reduceIte,
    sub_self, zero_mul, Finset.sum_const_zero, add_zero, zero_add, Function.comp_apply]

private lemma two_mul_card_edgeFinset_mul_sq_le_dotProduct {U : Type*} [Fintype U]
    (H : SimpleGraph U) [DecidableRel H.Adj] {y : U → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hy : ∀ u, a ≤ y u) :
    2 * (H.edgeFinset.card : ℝ) * a ^ 2 ≤ y ⬝ᵥ (H.adjMatrix ℝ *ᵥ y) := by
  rw [H.dotProduct_adjMatrix_mulVec_eq_sum_edgeFinset y y]
  calc 2 * (H.edgeFinset.card : ℝ) * a ^ 2
      = ∑ _e ∈ H.edgeFinset, (2 * a ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ e ∈ H.edgeFinset,
          Sym2.lift ⟨fun u v ↦ y u * y v + y v * y u, fun _ _ ↦ add_comm _ _⟩ e :=
        Finset.sum_le_sum fun e _ ↦ by
          induction e using Sym2.ind with | _ u v =>
          simp only [Sym2.lift_mk]
          have hprod : a * a ≤ y u * y v := mul_le_mul (hy u) (hy v) ha (ha.trans (hy u))
          linarith

private lemma dotProduct_le_two_mul_card_edgeFinset_mul_sq {U : Type*} [Fintype U]
    (H : SimpleGraph U) [DecidableRel H.Adj] {y : U → ℝ} {b : ℝ}
    (hy_nn : ∀ u, 0 ≤ y u) (hy : ∀ u, y u ≤ b) :
    y ⬝ᵥ (H.adjMatrix ℝ *ᵥ y) ≤ 2 * (H.edgeFinset.card : ℝ) * b ^ 2 := by
  rw [H.dotProduct_adjMatrix_mulVec_eq_sum_edgeFinset y y]
  calc ∑ e ∈ H.edgeFinset,
          Sym2.lift ⟨fun u v ↦ y u * y v + y v * y u, fun _ _ ↦ add_comm _ _⟩ e
      ≤ ∑ _e ∈ H.edgeFinset, (2 * b ^ 2) :=
        Finset.sum_le_sum fun e _ ↦ by
          induction e using Sym2.ind with | _ u v =>
          simp only [Sym2.lift_mk]
          have hprod : y u * y v ≤ b * b :=
            mul_le_mul (hy u) (hy v) (hy_nn v) ((hy_nn u).trans (hy u))
          linarith
    _ = 2 * (H.edgeFinset.card : ℝ) * b ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring

private lemma clique_right_loss_bound {k m : ℕ} (hk : 1 ≤ k) {Q C₀ r eX n_r : ℝ}
    (hn_r : 1 ≤ n_r) (hX_ub : eX ≤ Q * n_r + C₀) (hr_sq_ge : n_r / 2 ≤ r ^ 2)
    (hr_pos : 0 < r)
    (hr_ge_L₀ : 16 * (k : ℝ) ^ 2 * ((k : ℝ) + 2 * (m : ℝ)) * (max 0 Q + max 0 C₀ + 1) +
      16 * (k.choose 2 : ℝ) * (k : ℝ) ^ 2 + (k : ℝ) + 2 * (m : ℝ) + 2 ≤ r) :
    let a : ℝ := (k : ℝ) / r
    let δ : ℝ := (k : ℝ) * ((k : ℝ) + 2 * (m : ℝ)) / r ^ 2
    2 * eX * ((a + δ) ^ 2 - (a - δ) ^ 2) + 2 * (k.choose 2 : ℝ) * (a + δ) ^ 2 ≤ 17 / 16 := by
  set L₀ : ℝ := 16 * (k : ℝ) ^ 2 * ((k : ℝ) + 2 * (m : ℝ)) * (max 0 Q + max 0 C₀ + 1) +
    16 * (k.choose 2 : ℝ) * (k : ℝ) ^ 2 + (k : ℝ) + 2 * (m : ℝ) + 2
  set a : ℝ := (k : ℝ) / r
  set δ : ℝ := (k : ℝ) * ((k : ℝ) + 2 * (m : ℝ)) / r ^ 2
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hr_gt_km : (k : ℝ) + 2 * (m : ℝ) ≤ r := by
    have h1 : 0 ≤ 16 * (k : ℝ) ^ 2 * ((k : ℝ) + 2 * (m : ℝ)) * (max 0 Q + max 0 C₀ + 1) := by
      positivity
    have h2 : 0 ≤ 16 * (k.choose 2 : ℝ) * (k : ℝ) ^ 2 := by positivity
    linarith
  have hδ_le_a : δ ≤ a := by
    calc δ = a * (((k : ℝ) + 2 * (m : ℝ)) / r) := by dsimp only [a, δ]; field_simp [hr_pos.ne']
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left ((div_le_one hr_pos).mpr hr_gt_km) (by positivity)
      _ = a := mul_one a
  have ha_add_ub : (a + δ) ^ 2 ≤ 4 * (k : ℝ) ^ 2 / r ^ 2 := by
    have hsum_le : a + δ ≤ 2 * a := by linarith
    have h0 : 0 ≤ a + δ := by dsimp only [a, δ]; positivity
    calc (a + δ) ^ 2 ≤ (2 * a) ^ 2 := pow_le_pow_left₀ h0 hsum_le 2
      _ = 4 * (k : ℝ) ^ 2 / r ^ 2 := by dsimp only [a]; ring
  have hdiff_sq : (a + δ) ^ 2 - (a - δ) ^ 2 =
      4 * (k : ℝ) ^ 2 * ((k : ℝ) + 2 * (m : ℝ)) / r ^ 3 := by
    dsimp only [a, δ]; field_simp [hr_pos.ne']; ring
  have hX_lin : eX ≤ (max 0 Q + max 0 C₀ + 1) * n_r := by
    have hQ : Q * n_r ≤ max 0 Q * n_r :=
      mul_le_mul_of_nonneg_right (le_max_right 0 Q) (by linarith)
    have hC : C₀ ≤ max 0 C₀ * n_r := by
      calc C₀ ≤ max 0 C₀ * 1 := by linarith [le_max_right (0 : ℝ) C₀]
        _ ≤ max 0 C₀ * n_r := mul_le_mul_of_nonneg_left hn_r (le_max_left 0 C₀)
    linarith
  have hterm1 : 2 * eX * ((a + δ) ^ 2 - (a - δ) ^ 2) ≤ 1 := by
    rw [hdiff_sq]
    have hr3_pos : 0 < r ^ 3 := by positivity
    rw [show 2 * eX * (4 * (k : ℝ) ^ 2 * ((k : ℝ) + 2 * (m : ℝ)) / r ^ 3) =
        8 * (k : ℝ) ^ 2 * ((k : ℝ) + 2 * (m : ℝ)) * eX / r ^ 3 by ring,
      div_le_one hr3_pos]
    have hn_le_2r2 : n_r ≤ 2 * r ^ 2 := by linarith
    have heX_r2 : eX ≤ (max 0 Q + max 0 C₀ + 1) * (2 * r ^ 2) :=
      hX_lin.trans (mul_le_mul_of_nonneg_left hn_le_2r2 (by positivity))
    calc 8 * (k : ℝ) ^ 2 * ((k : ℝ) + 2 * (m : ℝ)) * eX
        ≤ 8 * (k : ℝ) ^ 2 * ((k : ℝ) + 2 * (m : ℝ)) *
            ((max 0 Q + max 0 C₀ + 1) * (2 * r ^ 2)) :=
          mul_le_mul_of_nonneg_left heX_r2 (by positivity)
      _ = 16 * (k : ℝ) ^ 2 * ((k : ℝ) + 2 * (m : ℝ)) *
            (max 0 Q + max 0 C₀ + 1) * r ^ 2 := by ring
      _ ≤ L₀ * r ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp only [L₀]
          have : 0 ≤ 16 * (k.choose 2 : ℝ) * (k : ℝ) ^ 2 := by positivity
          linarith
      _ ≤ r * r ^ 2 := mul_le_mul_of_nonneg_right hr_ge_L₀ (by positivity)
      _ = r ^ 3 := by ring
  have hterm2 : 2 * (k.choose 2 : ℝ) * (a + δ) ^ 2 ≤ 1 / 16 := by
    have h1 : 2 * (k.choose 2 : ℝ) * (a + δ) ^ 2 ≤
        8 * (k.choose 2 : ℝ) * (k : ℝ) ^ 2 / r ^ 2 := by
      calc 2 * (k.choose 2 : ℝ) * (a + δ) ^ 2
          ≤ 2 * (k.choose 2 : ℝ) * (4 * (k : ℝ) ^ 2 / r ^ 2) :=
            mul_le_mul_of_nonneg_left ha_add_ub (by positivity)
        _ = 8 * (k.choose 2 : ℝ) * (k : ℝ) ^ 2 / r ^ 2 := by ring
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity : 0 < r ^ 2)]
    have hL1 : 16 * (k.choose 2 : ℝ) * (k : ℝ) ^ 2 ≤ L₀ := by
      dsimp only [L₀]
      have : 0 ≤ 16 * (k : ℝ) ^ 2 * ((k : ℝ) + 2 * (m : ℝ)) * (max 0 Q + max 0 C₀ + 1) := by
        positivity
      linarith
    have h16 : 16 ≤ L₀ := by
      dsimp only [L₀]
      have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk_r
      have hkm : (1 : ℝ) ≤ (k : ℝ) + 2 * (m : ℝ) := by linarith
      have hqc : (1 : ℝ) ≤ max 0 Q + max 0 C₀ + 1 := by
        linarith [le_max_left (0 : ℝ) Q, le_max_left (0 : ℝ) C₀]
      have hprod1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 * ((k : ℝ) + 2 * (m : ℝ)) := by
        simpa using mul_le_mul hk2 hkm zero_le_one (by positivity)
      have hprod2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 * ((k : ℝ) + 2 * (m : ℝ)) *
          (max 0 Q + max 0 C₀ + 1) := by
        simpa using mul_le_mul hprod1 hqc zero_le_one (by positivity)
      have hpos2 : 0 ≤ 16 * (k.choose 2 : ℝ) * (k : ℝ) ^ 2 := by positivity
      linarith
    have hr2_ge : 16 * (16 * (k.choose 2 : ℝ) * (k : ℝ) ^ 2) ≤ r ^ 2 := by
      calc 16 * (16 * (k.choose 2 : ℝ) * (k : ℝ) ^ 2)
          ≤ L₀ * L₀ := mul_le_mul h16 hL1 (by positivity) (by positivity)
        _ ≤ r * r := mul_le_mul hr_ge_L₀ hr_ge_L₀ (by positivity) hr_pos.le
        _ = r ^ 2 := by ring
    linarith
  linarith

private lemma isClique_of_spex_partition_at {V : Type*} [Fintype V] [DecidableEq V]
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph V} [DecidableRel G.Adj]
    {k m : ℕ} (hk : 1 ≤ k) {Q C₀ : ℝ}
    {X_n : SimpleGraph (Fin (Fintype.card V - k))} [DecidableRel X_n.Adj]
    (hEX_n : IsGraphInEXContains
      (completeBipartiteGraph (Fin k) (Fin (Fintype.card V - k))) ℱ
      ((⊤ : SimpleGraph (Fin k)).join X_n))
    (hX_ub : (X_n.edgeFinset.card : ℝ) ≤ Q * (Fintype.card V : ℝ) + C₀)
    (hn_large :
      let L₀ : ℝ := 16 * (k : ℝ) ^ 2 * ((k : ℝ) + 2 * (m : ℝ)) * (max 0 Q + max 0 C₀ + 1) +
        16 * (k.choose 2 : ℝ) * (k : ℝ) ^ 2 + (k : ℝ) + 2 * (m : ℝ) + 2
      max (2 * k + 1) ⌈2 * L₀ ^ 2⌉₊ ≤ Fintype.card V)
    (hG : IsGraphInSPEX ℱ G) {x : V → ℝ} {z : V}
    (hx_nn : ∀ u, 0 ≤ x u) (hx_le : ∀ u, x u ≤ 1) (hxz : x z = 1)
    (heig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    {L' : Finset V} (hL'_card : L'.card = k) (hz : z ∈ L')
    (hL'_lb : ∀ w ∈ L', 1 - 1 / (4 * (k : ℝ) ^ 3) ≤ x w)
    (hadj : ∀ u ∈ L', ∀ w ∉ L', G.Adj u w)
    (hdeg : ∀ v ∉ L', (G.neighborFinset v ∩ (Finset.univ \ L')).card ≤ m) :
    G.IsClique (L' : Set V) := by
  classical
  let L₀ : ℝ := 16 * (k : ℝ) ^ 2 * ((k : ℝ) + 2 * (m : ℝ)) * (max 0 Q + max 0 C₀ + 1) +
    16 * (k.choose 2 : ℝ) * (k : ℝ) ^ 2 + (k : ℝ) + 2 * (m : ℝ) + 2
  have hn2k : 2 * k + 1 ≤ Fintype.card V := (le_max_left _ _).trans hn_large
  have hnL : ⌈2 * L₀ ^ 2⌉₊ ≤ Fintype.card V := (le_max_right _ _).trans hn_large
  have hkn : k ≤ Fintype.card V := by omega
  have hcard_sum : Fintype.card (Fin k ⊕ Fin (Fintype.card V - k)) = Fintype.card V := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  obtain ⟨_, hH_free, hH_edges⟩ := isGraphInEXContains_iff.mp hEX_n
  rw [hcard_sum] at hH_edges
  set r := G.adjSpectralRadius
  have hfree_bip : FamilyFree ℱ (completeBipartiteGraph (Fin k) (Fin (Fintype.card V - k))) :=
    hH_free.of_le (completeBipartiteGraph_le_join_top k X_n)
  have hr_sqrt : Real.sqrt ((k : ℝ) * ((Fintype.card V : ℝ) - (k : ℝ))) ≤ r := by
    let eqv : V ≃ Fin k ⊕ Fin (Fintype.card V - k) := Fintype.equivOfCardEq hcard_sum.symm
    let K : SimpleGraph V :=
      (completeBipartiteGraph (Fin k) (Fin (Fintype.card V - k))).comap eqv
    have hiso : K ≃g completeBipartiteGraph (Fin k) (Fin (Fintype.card V - k)) :=
      Iso.comap eqv (completeBipartiteGraph (Fin k) (Fin (Fintype.card V - k)))
    have hle := (isGraphInSPEX_iff_forall_le.mp hG).2 (hiso.familyFree_iff.mpr hfree_bip)
    rwa [hiso.adjSpectralRadius_eq, adjSpectralRadius_completeBipartiteGraph_fin,
      Nat.cast_sub hkn] at hle
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hn_r : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 1 ≤ Fintype.card V)
  have hnk_ge : (Fintype.card V : ℝ) / 2 ≤ (k : ℝ) * ((Fintype.card V : ℝ) - (k : ℝ)) := by
    have hsub : (Fintype.card V : ℝ) / 2 ≤ (Fintype.card V : ℝ) - (k : ℝ) := by
      have : (2 * k : ℝ) ≤ (Fintype.card V : ℝ) := by
        exact_mod_cast (by omega : 2 * k ≤ Fintype.card V)
      linarith
    nlinarith
  have hr_sq_ge : (Fintype.card V : ℝ) / 2 ≤ r ^ 2 := by
    have h1 : (Fintype.card V : ℝ) / 2 ≤
        Real.sqrt ((k : ℝ) * ((Fintype.card V : ℝ) - (k : ℝ))) ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]; exact hnk_ge
    exact h1.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hr_sqrt 2)
  have hr_ge_L₀ : L₀ ≤ r := by
    have hL₀_nn : 0 ≤ L₀ := by dsimp only [L₀]; positivity
    have h2L : 2 * L₀ ^ 2 ≤ (Fintype.card V : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hnL)
    have hsq : L₀ ^ 2 ≤ r ^ 2 := by linarith
    nlinarith [G.adjSpectralRadius_nonneg]
  have hk2m_L₀ : (k : ℝ) + 2 * (m : ℝ) + 2 ≤ L₀ := by
    dsimp only [L₀]
    have h1 : 0 ≤ 16 * (k : ℝ) ^ 2 * ((k : ℝ) + 2 * (m : ℝ)) * (max 0 Q + max 0 C₀ + 1) := by
      positivity
    have h2 : 0 ≤ 16 * (k.choose 2 : ℝ) * (k : ℝ) ^ 2 := by positivity
    linarith
  have hr_pos : 0 < r := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hmr : (m : ℝ) < r := by linarith
  by_contra hnot_clq
  have hex_miss : ∃ u₁ ∈ L', ∃ u₂ ∈ L', u₁ ≠ u₂ ∧ ¬ G.Adj u₁ u₂ := by
    by_contra! hall
    exact hnot_clq fun u₁ hu₁ u₂ hu₂ hne ↦ hall u₁ hu₁ u₂ hu₂ hne
  obtain ⟨u₁, hu₁, u₂, hu₂, hu_ne, hu_nadj⟩ := hex_miss
  have hcompl_card : (Finset.univ \ L').card = Fintype.card V - k := by
    have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ L')
    rw [Finset.card_univ, hL'_card] at h2; omega
  let eqvL : Fin k ≃ (L' : Set V) := (L'.equivFinOfCardEq hL'_card).symm
  let eqvR : Fin (Fintype.card V - k) ≃ ((Finset.univ \ L' : Finset V) : Set V) :=
    ((Finset.univ \ L').equivFinOfCardEq hcompl_card).symm
  let G_L : SimpleGraph (Fin k) := (G.induce (L' : Set V)).comap eqvL
  let Y : SimpleGraph (Fin (Fintype.card V - k)) :=
    (G.induce ((Finset.univ \ L' : Finset V) : Set V)).comap eqvR
  let φ : G_L.join Y ≃g G :=
    { toFun := Sum.elim (fun i ↦ (eqvL i).1) (fun j ↦ (eqvR j).1)
      invFun := fun v ↦ if hv : v ∈ L' then .inl (eqvL.symm ⟨v, hv⟩)
        else .inr (eqvR.symm ⟨v, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)⟩)
      left_inv := fun
        | .inl _ => by simp
        | .inr j => by simp [(Finset.mem_sdiff.mp (eqvR j).2).2]
      right_inv := fun v ↦ by by_cases hv : v ∈ L' <;> simp [hv]
      map_rel_iff' := by
        rintro (i | j) (i' | j')
        · rfl
        · simp [hadj (eqvL i).1 (eqvL i).2 (eqvR j').1 (Finset.mem_sdiff.mp (eqvR j').2).2]
        · simp [(hadj (eqvL i').1 (eqvL i').2 (eqvR j).1 (Finset.mem_sdiff.mp (eqvR j).2).2).symm]
        · rfl }
  let x' : Fin k ⊕ Fin (Fintype.card V - k) → ℝ := x ∘ φ
  have hx'_inl : ∀ i : Fin k, (x' ∘ Sum.inl) i = x (eqvL i).1 := fun _ ↦ rfl
  have hx'_inr : ∀ j : Fin (Fintype.card V - k), (x' ∘ Sum.inr) j = x (eqvR j).1 := fun _ ↦ rfl
  have heig' : (G_L.join Y).adjMatrix ℝ *ᵥ x' = (G_L.join Y).adjSpectralRadius • x' := by
    rw [φ.adjSpectralRadius_eq]; exact eigenvector_comp_iso φ heig
  have hx'_ne : x' ≠ 0 := fun h0 ↦ by
    have h1 : x' (.inl (eqvL.symm ⟨z, hz⟩)) = 0 := congrFun h0 (.inl (eqvL.symm ⟨z, hz⟩))
    have h2 : x' (.inl (eqvL.symm ⟨z, hz⟩)) = x z := by
      change x (eqvL (eqvL.symm ⟨z, hz⟩)).1 = x z; simp
    linarith
  -- Left-part gain ≥ 9 / 8 from the missing edge {i₁, i₂} in G_L
  let i₁ : Fin k := eqvL.symm ⟨u₁, hu₁⟩
  let i₂ : Fin k := eqvL.symm ⟨u₂, hu₂⟩
  have hi_ne : i₁ ≠ i₂ := fun h ↦ hu_ne (congrArg Subtype.val (eqvL.symm.injective h))
  have hi_nadj : ¬ G_L.Adj i₁ i₂ := by
    simp only [G_L, comap_adj, i₁, i₂, Equiv.apply_symm_apply]; exact hu_nadj
  have he_mem : s(i₁, i₂) ∈ (⊤ : SimpleGraph (Fin k)).edgeFinset \ G_L.edgeFinset := by
    rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeFinset]
    exact ⟨hi_ne, hi_nadj⟩
  have hsdiff_emp : G_L.edgeFinset \ (⊤ : SimpleGraph (Fin k)).edgeFinset = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      obtain ⟨he1, he2⟩ := Finset.mem_sdiff.mp he
      induction e using Sym2.ind with | _ a b =>
      exact he2 ((⊤ : SimpleGraph (Fin k)).mem_edgeFinset.mpr (G_L.ne_of_adj
        (G_L.mem_edgeFinset.mp he1)))
  have hxL_lb : ∀ i : Fin k, 3 / 4 ≤ (x' ∘ Sum.inl) i := fun i ↦ by
    have h4 : (1 : ℝ) / (4 * (k : ℝ) ^ 3) ≤ 1 / 4 := by
      have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hk_r
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    rw [hx'_inl i]
    linarith [hL'_lb (eqvL i).1 (eqvL i).2]
  have hgain_L : 9 / 8 ≤
      (x' ∘ Sum.inl) ⬝ᵥ (((⊤ : SimpleGraph (Fin k)).adjMatrix ℝ - G_L.adjMatrix ℝ) *ᵥ
        (x' ∘ Sum.inl)) := by
    rw [dotProduct_adjMatrix_sub_mulVec_self_eq_two_mul_sum_sdiff_edgeFinset G_L ⊤, hsdiff_emp,
      Finset.sum_empty, sub_zero]
    have hsingle := Finset.single_le_sum (f := Sym2.lift ⟨fun a b ↦
        (x' ∘ Sum.inl) a * (x' ∘ Sum.inl) b, fun _ _ ↦ mul_comm _ _⟩)
      (fun e _ ↦ by
        induction e using Sym2.ind with | _ a b =>
        exact mul_nonneg (by linarith [hxL_lb a]) (by linarith [hxL_lb b])) he_mem
    simp only [Sym2.lift_mk] at hsingle
    have hprod : (3 / 4 : ℝ) * (3 / 4) ≤ (x' ∘ Sum.inl) i₁ * (x' ∘ Sum.inl) i₂ :=
      mul_le_mul (hxL_lb i₁) (hxL_lb i₂) (by norm_num) (by linarith [hxL_lb i₁])
    linarith
  -- Right-part eigenweight sandwich: a - δ ≤ x' (.inr j) ≤ a + δ
  set a : ℝ := (k : ℝ) / r
  set δ : ℝ := (k : ℝ) * ((k : ℝ) + 2 * (m : ℝ)) / r ^ 2
  have ha_sub_nn : 0 ≤ a - δ := by
    have h1 : a - δ = (k : ℝ) * (r - ((k : ℝ) + 2 * (m : ℝ))) / r ^ 2 := by
      dsimp only [a, δ]; field_simp [hr_pos.ne']
    rw [h1]; exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
  have hxR_lb : ∀ j : Fin (Fintype.card V - k), a - δ ≤ (x' ∘ Sum.inr) j := fun j ↦ by
    rw [hx'_inr j]
    have hv_not : (eqvR j).1 ∉ L' := (Finset.mem_sdiff.mp (eqvR j).2).2
    have hge := eigenweight_notMem_ge hx_nn hx_le heig hL'_card hr_pos hz hxz hadj hv_not
    have hle_δ : (k : ℝ) ^ 2 / r ^ 2 ≤ δ := by
      dsimp only [δ]
      exact div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
    dsimp only [a]; linarith
  have hxR_ub : ∀ j : Fin (Fintype.card V - k), (x' ∘ Sum.inr) j ≤ a + δ := fun j ↦ by
    rw [hx'_inr j]
    have hv_not : (eqvR j).1 ∉ L' := (Finset.mem_sdiff.mp (eqvR j).2).2
    have hub := eigenweight_le_mul_inv_add hx_nn hx_le heig hL'_card hr_pos hmr hdeg (eqvR j).1
    have hd_le : ((G.neighborFinset (eqvR j).1 ∩ (Finset.univ \ L')).card : ℝ) ≤ (m : ℝ) :=
      Nat.cast_le.mpr (hdeg (eqvR j).1 hv_not)
    have hrm_ge : r / 2 ≤ r - (m : ℝ) := by linarith
    have hfrac : (k : ℝ) *
        (((G.neighborFinset (eqvR j).1 ∩ (Finset.univ \ L')).card : ℝ) / (r * (r - (m : ℝ)))) ≤
        2 * (k : ℝ) * (m : ℝ) / r ^ 2 := by
      have h1 : ((G.neighborFinset (eqvR j).1 ∩ (Finset.univ \ L')).card : ℝ) /
          (r * (r - (m : ℝ))) ≤ (m : ℝ) / (r * (r / 2)) :=
        div_le_div₀ (Nat.cast_nonneg _) hd_le (by positivity)
          (mul_le_mul_of_nonneg_left hrm_ge hr_pos.le)
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) k)
      refine h2.trans_eq ?_; field_simp [hr_pos.ne']
    have hle_δ : 2 * (k : ℝ) * (m : ℝ) / r ^ 2 ≤ δ := by
      dsimp only [δ]
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have hexp : (k : ℝ) * (1 / r +
        ((G.neighborFinset (eqvR j).1 ∩ (Finset.univ \ L')).card : ℝ) / (r * (r - (m : ℝ)))) =
        a + (k : ℝ) * (((G.neighborFinset (eqvR j).1 ∩ (Finset.univ \ L')).card : ℝ) /
          (r * (r - (m : ℝ)))) := by dsimp only [a]; ring
    linarith
  -- Edge upper bound Y.edgeFinset.card ≤ X_n.edgeFinset.card + k.choose 2
  have hY_edges_le : Y.edgeFinset.card ≤ X_n.edgeFinset.card + k.choose 2 := by
    have hG_free : FamilyFree ℱ (G_L.join Y) :=
      φ.familyFree_iff.mpr (isGraphInSPEX_iff.mp hG).1
    have hbip_le : completeBipartiteGraph (Fin k) (Fin (Fintype.card V - k)) ≤ G_L.join Y := by
      rintro (i | j) (i' | j') hadj' <;> simp at hadj' ⊢
    have hle_ex := card_edgeFinset_le_exContains_of_fintype ⟨Copy.ofLE _ _ hbip_le⟩ hG_free
    rw [hcard_sum, ← hH_edges, card_edgeFinset_join, card_edgeFinset_join_top,
      Fintype.card_fin, Fintype.card_fin] at hle_ex
    omega
  -- Lower bound on right-part quadratic difference
  have hX_q := two_mul_card_edgeFinset_mul_sq_le_dotProduct X_n ha_sub_nn hxR_lb
  have hY_q := dotProduct_le_two_mul_card_edgeFinset_mul_sq Y (y := x' ∘ Sum.inr)
    (fun j ↦ hx_nn (eqvR j).1) hxR_ub
  have hY_cast : (Y.edgeFinset.card : ℝ) ≤ (X_n.edgeFinset.card : ℝ) + (k.choose 2 : ℝ) := by
    exact_mod_cast hY_edges_le
  have ha_add_nn : 0 ≤ 2 * (a + δ) ^ 2 := by positivity
  have hY_q' : (x' ∘ Sum.inr) ⬝ᵥ (Y.adjMatrix ℝ *ᵥ (x' ∘ Sum.inr)) ≤
      2 * (X_n.edgeFinset.card : ℝ) * (a + δ) ^ 2 + 2 * (k.choose 2 : ℝ) * (a + δ) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right hY_cast ha_add_nn
    linarith
  have hcomb := clique_right_loss_bound hk hn_r hX_ub hr_sq_ge hr_pos hr_ge_L₀
  have hloss_R : -(17 / 16 : ℝ) ≤
      (x' ∘ Sum.inr) ⬝ᵥ ((X_n.adjMatrix ℝ - Y.adjMatrix ℝ) *ᵥ (x' ∘ Sum.inr)) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]
    dsimp only at hcomb
    linarith only [hX_q, hY_q', hcomb]
  have hquad_pos : 0 < x' ⬝ᵥ ((((⊤ : SimpleGraph (Fin k)).join X_n).adjMatrix ℝ -
      (G_L.join Y).adjMatrix ℝ) *ᵥ x') := by
    rw [dotProduct_join_sub_join_mulVec]
    linarith only [hgain_L, hloss_R]
  have hlt := adjSpectralRadius_lt_of_quad_sub_pos hx'_ne heig' hquad_pos
  rw [φ.adjSpectralRadius_eq] at hlt
  let eqvV : V ≃ Fin k ⊕ Fin (Fintype.card V - k) := Fintype.equivOfCardEq hcard_sum.symm
  let H_V : SimpleGraph V := ((⊤ : SimpleGraph (Fin k)).join X_n).comap eqvV
  have hiso_H : H_V ≃g (⊤ : SimpleGraph (Fin k)).join X_n :=
    Iso.comap eqvV ((⊤ : SimpleGraph (Fin k)).join X_n)
  have hle_spex := (isGraphInSPEX_iff_forall_le.mp hG).2 (hiso_H.familyFree_iff.mpr hH_free)
  rw [hiso_H.adjSpectralRadius_eq] at hle_spex
  linarith

/-- **Lemma 2.16 (`\label{Lemma SPEX L' clique}`, `main2.tex` lines 436–444)**:
under `1 ≤ k`, `ex(n, ℱ) = O(n)`, `K_{k+1, ∞}` not `ℱ`-free, `CommonCaseSetup ℱ k`, and
`K_k + X n ∈ EX^{K_{k, n - k}}(n, ℱ)` eventually with `e(X n) ≤ Q * n + C₀`, for sufficiently
large `n = Fintype.card V` and every `G` with `IsGraphInSPEX ℱ G`, the dominating `k`-set `L'`
from Proposition 2.2 induces a clique in `G`. -/
theorem isClique_spex_left_part {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {k : ℕ} (hk : 1 ≤ k)
    (hex : (fun n : ℕ ↦ (exFamily n ℱ : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)))
    (hnot_bip : ¬ FamilyFree ℱ (completeBipartiteGraph (Fin (k + 1)) ℕ))
    (hcase : CommonCaseSetup ℱ k) (X : ∀ n : ℕ, SimpleGraph (Fin (n - k)))
    (hEX : ∀ᶠ n : ℕ in Filter.atTop,
      IsGraphInEXContains (completeBipartiteGraph (Fin k) (Fin (n - k))) ℱ
        ((⊤ : SimpleGraph (Fin k)).join (X n)))
    (hX_edges : ∃ Q C₀ : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
      (by classical exact ((X n).edgeFinset.card : ℝ)) ≤ Q * (n : ℝ) + C₀) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ N₁ : ℕ,
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        N₁ ≤ Fintype.card V → IsGraphInSPEX ℱ G →
        ∀ {x : V → ℝ} {z : V}, (∀ u, 0 ≤ x u) → (∀ u, x u ≤ 1) → x z = 1 →
          G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x →
          ∃ L' : Finset V, L'.card = k ∧ z ∈ L' ∧ G.IsClique (L' : Set V) ∧
            (∀ u ∈ L', ∀ w ∉ L', G.Adj u w) ∧
            (∀ v ∉ L', (G.neighborFinset v ∩ (Finset.univ \ L')).card ≤ m - 1) := by
  classical
  obtain ⟨m, hm, N₀, hN₀⟩ := exists_common_spex_partition hk hex hnot_bip hcase
  obtain ⟨Q, C₀, hQC⟩ := hX_edges
  obtain ⟨N_ex, hN_ex⟩ := Filter.eventually_atTop.mp (hEX.and hQC)
  let L₀ : ℝ := 16 * (k : ℝ) ^ 2 * ((k : ℝ) + 2 * (m : ℝ)) * (max 0 Q + max 0 C₀ + 1) +
    16 * (k.choose 2 : ℝ) * (k : ℝ) ^ 2 + (k : ℝ) + 2 * (m : ℝ) + 2
  refine ⟨m, hm, max N₀ (max N_ex (max (2 * k + 1) ⌈2 * L₀ ^ 2⌉₊)),
    fun {V} _ _ G _ hn hG {x z} hx_nn hx_le hxz heig ↦ ?_⟩
  obtain ⟨L', hL'_card, hz, hL'_lb, hadj, hdeg⟩ :=
    hN₀ G ((le_max_left _ _).trans hn) hG hx_nn hx_le hxz heig
  obtain ⟨hEX_n, hQC_n⟩ := hN_ex (Fintype.card V)
    ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hclq := isClique_of_spex_partition_at hk hEX_n hQC_n
    ((le_max_right _ _).trans ((le_max_right _ _).trans hn)) hG hx_nn hx_le hxz heig hL'_card hz
    hL'_lb hadj fun v hv ↦ (hdeg v hv).trans (Nat.sub_le m 1)
  exact ⟨L', hL'_card, hz, hclq, hadj, hdeg⟩

/-! ### 3. Equation (2) (`\label{eigenweight small terms refined}`) and `SPEX` Join Structure -/

/-- Dominating-clique symmetry (`main2.tex` line 446): if `L'` is a clique in `G` and adjacent to
every vertex outside `L'`, and `z ∈ L'` satisfies `x z = 1` for `G.adjMatrix ℝ *ᵥ x = r • x` with
`-1 < r`, then `x u = 1` for every `u ∈ L'`. -/
theorem eigenweight_eq_one_of_isClique {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ} {r : ℝ}
    (hr : -1 < r) (heig : G.adjMatrix ℝ *ᵥ x = r • x) {L' : Finset V}
    (hclq : G.IsClique (L' : Set V)) (hadj : ∀ u ∈ L', ∀ w ∉ L', G.Adj u w)
    {z : V} (hz : z ∈ L') (hxz : x z = 1) {u : V} (hu : u ∈ L') :
    x u = 1 := by
  classical
  have hdom : ∀ v ∈ L', G.neighborFinset v = Finset.univ.erase v := fun v hv ↦ by
    ext w
    simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨fun hvw ↦ (G.ne_of_adj hvw).symm, fun hne ↦ ?_⟩
    by_cases hw : w ∈ L'
    · exact hclq hv hw hne.symm
    · exact hadj v hv w hw
  have heq_sum : ∀ v ∈ L', (r + 1) * x v = ∑ w : V, x w := fun v hv ↦ by
    have hrow := sum_neighborFinset_eq_mul_of_eigenvector heig v
    rw [hdom v hv] at hrow
    have htot := Finset.add_sum_erase Finset.univ x (Finset.mem_univ v)
    linarith
  have hu_eq := heq_sum u hu
  have hz_eq := heq_sum z hz
  rw [hxz, mul_one] at hz_eq
  have hpos : 0 < r + 1 := by linarith
  nlinarith

/-- **Equation (2) (`\label{eigenweight small terms refined}`, `main2.tex` lines 446–449)**:
when `L'` is a `k`-clique completely joined to `Finset.univ \ L'` and `z ∈ L'` has `x z = 1` with
`0 < r` and `0 ≤ x`, every `v ∉ L'` satisfies `k / r ≤ x v`. -/
theorem eigenweight_ge_div_of_isClique {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ} {r : ℝ}
    (hx_nn : ∀ u, 0 ≤ x u) (hr : 0 < r) (heig : G.adjMatrix ℝ *ᵥ x = r • x)
    {L' : Finset V} {k : ℕ} (hL'_card : L'.card = k) (hclq : G.IsClique (L' : Set V))
    (hadj : ∀ u ∈ L', ∀ w ∉ L', G.Adj u w) {z : V} (hz : z ∈ L') (hxz : x z = 1)
    {v : V} (hv : v ∉ L') :
    (k : ℝ) / r ≤ x v := by
  classical
  have hsub : L' ⊆ G.neighborFinset v := fun u hu ↦
    (mem_neighborFinset G v u).mpr (hadj u hu v hv).symm
  have hrow := sum_neighborFinset_eq_mul_of_eigenvector heig v
  have hsumL : (k : ℝ) = ∑ u ∈ L', x u := by
    calc (k : ℝ) = ∑ _u ∈ L', (1 : ℝ) := by rw [Finset.sum_const, hL'_card, nsmul_eq_mul, mul_one]
      _ = ∑ u ∈ L', x u := Finset.sum_congr rfl fun u hu ↦
          (eigenweight_eq_one_of_isClique (by linarith) heig hclq hadj hz hxz hu).symm
  have hge : (k : ℝ) ≤ r * x v :=
    hsumL.trans_le (hrow ▸ Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦ hx_nn u)
  exact (div_le_iff₀ hr).mpr (by linarith)

/-- Canonical Perron-vector estimates on `(⊤ : SimpleGraph (Fin k)).join Y`: whenever `1 ≤ k`,
every vertex of `Y` has degree at most `m`, and
`k + m < ((⊤ : SimpleGraph (Fin k)).join Y).adjSpectralRadius`, every max-normalized Perron vector
`x` satisfies `x (.inl i) = 1` on `Fin k` and the Equation (2), Lemma 2.13, and Lemma 2.14 bounds
on `U`. -/
theorem perron_bounds_of_join_top {U : Type*} [Fintype U] {k m : ℕ} (hk : 1 ≤ k)
    (Y : SimpleGraph U) [DecidableRel Y.Adj] (hdeg : ∀ u : U, Y.degree u ≤ m)
    (hr_gt : (k : ℝ) + (m : ℝ) < ((⊤ : SimpleGraph (Fin k)).join Y).adjSpectralRadius)
    {x : Fin k ⊕ U → ℝ} {z : Fin k ⊕ U}
    (hx_nn : ∀ w, 0 ≤ x w) (hx_le : ∀ w, x w ≤ 1) (hxz : x z = 1)
    (heig : ((⊤ : SimpleGraph (Fin k)).join Y).adjMatrix ℝ *ᵥ x =
      ((⊤ : SimpleGraph (Fin k)).join Y).adjSpectralRadius • x) :
    let r := ((⊤ : SimpleGraph (Fin k)).join Y).adjSpectralRadius
    (∀ i : Fin k, x (.inl i) = 1) ∧
      (∀ u : U, (k : ℝ) / r ≤ x (.inr u)) ∧
      (∀ u : U, x (.inr u) ≤ (k : ℝ) / (r - (m : ℝ))) ∧
      (∀ u : U, x (.inr u) ≤ (k : ℝ) * (1 / r + (Y.degree u : ℝ) / (r * (r - (m : ℝ))))) := by
  classical
  set H := (⊤ : SimpleGraph (Fin k)).join Y
  set r := H.adjSpectralRadius
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hr_pos : 0 < r := by linarith
  have hmr : (m : ℝ) < r := by linarith
  let L' : Finset (Fin k ⊕ U) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  have hmem_L' : ∀ w : Fin k ⊕ U, w ∈ L' ↔ ∃ i : Fin k, w = .inl i := fun w ↦ by
    simp [L', eq_comm]
  have hL'_card : L'.card = k := by rw [Finset.card_map, Finset.card_fin]
  have hclq : H.IsClique (L' : Set (Fin k ⊕ U)) := fun a ha b hb hne ↦ by
    obtain ⟨ia, rfl⟩ := (hmem_L' a).mp ha
    obtain ⟨ib, rfl⟩ := (hmem_L' b).mp hb
    exact join_adj_inl.mpr fun h ↦ hne (congrArg Sum.inl h)
  have hadj : ∀ a ∈ L', ∀ b ∉ L', H.Adj a b := fun a ha b hb ↦ by
    obtain ⟨ia, rfl⟩ := (hmem_L' a).mp ha
    cases b with
    | inl ib => exact (hb ((hmem_L' (.inl ib)).mpr ⟨ib, rfl⟩)).elim
    | inr ub => exact join_adj_inl_inr ia ub
  have hcard_nb : ∀ u : U,
      (H.neighborFinset (.inr u) ∩ (Finset.univ \ L')).card = Y.degree u := fun u ↦ by
    rw [← Y.card_neighborFinset_eq_degree u]
    refine Finset.card_bij (fun w hw ↦ match w, hw with
      | .inl i, hw => absurd ((hmem_L' (.inl i)).mpr ⟨i, rfl⟩)
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw).2).2
      | .inr v, _ => v)
      (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ h ↦ ?_) (fun v hv ↦ ⟨.inr v, ?_, rfl⟩)
    · rcases w with i | v
      · exact absurd ((hmem_L' (.inl i)).mpr ⟨i, rfl⟩)
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw).2).2
      · exact (Y.mem_neighborFinset u v).mpr (join_adj_inr.mp
          ((H.mem_neighborFinset (.inr u) (.inr v)).mp (Finset.mem_inter.mp hw).1))
    · rcases w₁ with i₁ | v₁ <;> rcases w₂ with i₂ | v₂
      · exact absurd ((hmem_L' (.inl i₁)).mpr ⟨i₁, rfl⟩)
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw₁).2).2
      · exact absurd ((hmem_L' (.inl i₁)).mpr ⟨i₁, rfl⟩)
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw₁).2).2
      · exact absurd ((hmem_L' (.inl i₂)).mpr ⟨i₂, rfl⟩)
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw₂).2).2
      · exact congrArg Sum.inr h
    · refine Finset.mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr
        (join_adj_inr.mpr ((Y.mem_neighborFinset u v).mp hv)),
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm ↦ ?_⟩⟩
      obtain ⟨i, hi⟩ := (hmem_L' (.inr v)).mp hm; simp at hi
  have hdeg_H : ∀ w ∉ L', (H.neighborFinset w ∩ (Finset.univ \ L')).card ≤ m := fun w hw ↦ by
    cases w with
    | inl i => exact (hw ((hmem_L' (.inl i)).mpr ⟨i, rfl⟩)).elim
    | inr u => rw [hcard_nb u]; exact hdeg u
  have hinr_not : ∀ u : U, (.inr u : Fin k ⊕ U) ∉ L' := fun u hm ↦ by
    obtain ⟨i, hi⟩ := (hmem_L' (.inr u)).mp hm; simp at hi
  have hub1 : ∀ u : U, x (.inr u) ≤ (k : ℝ) / (r - (m : ℝ)) := fun u ↦
    eigenweight_le_div_sub hx_nn hx_le heig hL'_card hmr hdeg_H (hinr_not u)
  have hz_L' : z ∈ L' := by
    cases z with
    | inl i => exact (hmem_L' (.inl i)).mpr ⟨i, rfl⟩
    | inr u =>
      have hlt1 : (k : ℝ) / (r - (m : ℝ)) < 1 := (div_lt_one (sub_pos.mpr hmr)).mpr (by linarith)
      linarith [hub1 u]
  have hinl_eq : ∀ i : Fin k, x (.inl i) = 1 := fun i ↦
    eigenweight_eq_one_of_isClique (by linarith) heig hclq hadj hz_L' hxz
      ((hmem_L' (.inl i)).mpr ⟨i, rfl⟩)
  refine ⟨hinl_eq, fun u ↦ eigenweight_ge_div_of_isClique hx_nn hr_pos heig hL'_card hclq hadj
      hz_L' hxz (hinr_not u), hub1, fun u ↦ ?_⟩
  have h2 := eigenweight_le_mul_inv_add hx_nn hx_le heig hL'_card hr_pos hmr hdeg_H (.inr u)
  rwa [hcard_nb u] at h2

/-- **Join decomposition of `SPEXFamily n ℱ` (`main2.tex` line 446 & line 452)**:
under the hypotheses of Lemma 2.16, there exists `M_deg : ℕ` such that eventually every
`G ∈ SPEXFamily n ℱ` is isomorphic to `(⊤ : SimpleGraph (Fin k)).join Y` for some
`Y : SimpleGraph (Fin (n - k))` with `Y.maxDegree ≤ M_deg`. -/
theorem eventually_spexFamily_iso_join_top {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {k : ℕ}
    (hk : 1 ≤ k)
    (hex : (fun n : ℕ ↦ (exFamily n ℱ : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)))
    (hnot_bip : ¬ FamilyFree ℱ (completeBipartiteGraph (Fin (k + 1)) ℕ))
    (hcase : CommonCaseSetup ℱ k) (X : ∀ n : ℕ, SimpleGraph (Fin (n - k)))
    (hEX : ∀ᶠ n : ℕ in Filter.atTop,
      IsGraphInEXContains (completeBipartiteGraph (Fin k) (Fin (n - k))) ℱ
        ((⊤ : SimpleGraph (Fin k)).join (X n)))
    (hX_edges : ∃ Q C₀ : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
      (by classical exact ((X n).edgeFinset.card : ℝ)) ≤ Q * (n : ℝ) + C₀) :
    ∃ M_deg : ℕ, ∀ᶠ n : ℕ in Filter.atTop, ∀ G ∈ SPEXFamily n ℱ,
      ∃ Y : SimpleGraph (Fin (n - k)),
        Nonempty (G ≃g (⊤ : SimpleGraph (Fin k)).join Y) ∧
          (by classical exact Y.maxDegree) ≤ M_deg := by
  classical
  obtain ⟨m, _, N₁, hN₁⟩ := isClique_spex_left_part hk hex hnot_bip hcase X hEX hX_edges
  refine ⟨m - 1, Filter.eventually_atTop.mpr ⟨max k (max 1 N₁), fun n hn G hG ↦ ?_⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one
    ((le_max_left _ _).trans ((le_max_right _ _).trans hn))⟩⟩
  obtain ⟨x, z, hx_nn, hx_le, hxz, heig⟩ := exists_maxNorm_eigenvector_adjSpectralRadius G
  obtain ⟨L', hL'_card, _, hclq, hadj, hdeg⟩ := hN₁ G
    (by simpa using (le_max_right _ _).trans ((le_max_right _ _).trans hn))
    (isGraphInSPEX_fin_iff.mpr hG) hx_nn hx_le hxz heig
  have hcompl_card : (Finset.univ \ L').card = n - k := by
    have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ L')
    rw [Finset.card_fin, hL'_card] at h2; omega
  let eqvL : Fin k ≃ (L' : Set (Fin n)) := (L'.equivFinOfCardEq hL'_card).symm
  let eqvR : Fin (n - k) ≃ ((Finset.univ \ L' : Finset (Fin n)) : Set (Fin n)) :=
    ((Finset.univ \ L').equivFinOfCardEq hcompl_card).symm
  have hind_top : (G.induce (L' : Set (Fin n))).comap eqvL = (⊤ : SimpleGraph (Fin k)) := by
    ext i j
    simp only [comap_adj, top_adj]
    exact ⟨fun h hij ↦ (G.ne_of_adj h) (congrArg (fun a ↦ (eqvL a).1) hij),
      fun hne ↦ hclq (eqvL i).2 (eqvL j).2 fun h ↦ hne (eqvL.injective (Subtype.ext h))⟩
  let Y : SimpleGraph (Fin (n - k)) :=
    (G.induce ((Finset.univ \ L' : Finset (Fin n)) : Set (Fin n))).comap eqvR
  let isoL : (⊤ : SimpleGraph (Fin k)) ≃g G.induce (L' : Set (Fin n)) :=
    hind_top ▸ Iso.comap eqvL (G.induce (L' : Set (Fin n)))
  let φ : ((⊤ : SimpleGraph (Fin k)).join Y) ≃g G :=
    (joinIsoCongr' isoL (Iso.comap eqvR _)).trans (joinInduceComplIso G L' hadj)
  refine ⟨Y, ⟨φ.symm⟩, ?_⟩
  have hcongr : ∀ d₁ d₂ : DecidableRel Y.Adj,
      @maxDegree _ Y _ d₁ = @maxDegree _ Y _ d₂ := fun d₁ d₂ ↦ Subsingleton.elim d₁ d₂ ▸ rfl
  rw [hcongr _ (inferInstanceAs (DecidableRel Y.Adj))]
  refine maxDegree_le_of_forall_degree_le Y (m - 1) fun j ↦ ?_
  let embR : Fin (n - k) ↪ Fin n :=
    ⟨fun u ↦ (eqvR u).1, fun a b h ↦ eqvR.injective (Subtype.ext h)⟩
  rw [← Y.card_neighborFinset_eq_degree j, ← Finset.card_map embR]
  refine (Finset.card_le_card fun v hv ↦ ?_).trans
    (hdeg (eqvR j).1 (Finset.mem_sdiff.mp (eqvR j).2).2)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
  exact Finset.mem_inter.mpr
    ⟨(G.mem_neighborFinset _ _).mpr ((Y.mem_neighborFinset j u).mp hu), (eqvR u).2⟩

/-! ### 4. Rayleigh Comparison Lemmas on `K_k + Y` -/

/-- Lower bound `√(k * |U|) ≤ λ₁(K_k + Y)` via subgraph monotonicity from `K_{k, U}`. -/
theorem adjSpectralRadius_join_top_ge_sqrt {U : Type*} [Fintype U] (k : ℕ) (Y : SimpleGraph U)
    [DecidableRel Y.Adj] :
    Real.sqrt ((k : ℝ) * (Fintype.card U : ℝ)) ≤
      ((⊤ : SimpleGraph (Fin k)).join Y).adjSpectralRadius := by
  classical
  have hle := adjSpectralRadius_mono (completeBipartiteGraph_le_join_top k Y)
  rwa [adjSpectralRadius_completeBipartiteGraph, Fintype.card_fin] at hle

private lemma join_inr_le_add_two_mul {U : Type*} [Fintype U] {k m : ℕ} {Y : SimpleGraph U}
    [DecidableRel Y.Adj] {r : ℝ} (hr_pos : 0 < r) (h2m : 2 * (m : ℝ) ≤ r)
    (hdeg : ∀ u : U, Y.degree u ≤ m) {x : Fin k ⊕ U → ℝ}
    (hinr_ub : ∀ u : U, x (.inr u) ≤
      (k : ℝ) * (1 / r + (Y.degree u : ℝ) / (r * (r - (m : ℝ))))) (u : U) :
    (x ∘ Sum.inr) u ≤ (k : ℝ) / r + 2 * (k : ℝ) * (m : ℝ) / r ^ 2 := by
  have hrm_ge : r / 2 ≤ r - (m : ℝ) := by linarith
  have hd_le : (Y.degree u : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (hdeg u)
  have h1 : (Y.degree u : ℝ) / (r * (r - (m : ℝ))) ≤ (m : ℝ) / (r * (r / 2)) :=
    div_le_div₀ (Nat.cast_nonneg _) hd_le (by positivity)
      (mul_le_mul_of_nonneg_left hrm_ge hr_pos.le)
  have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) k)
  have h3 : (k : ℝ) * ((m : ℝ) / (r * (r / 2))) = 2 * (k : ℝ) * (m : ℝ) / r ^ 2 := by
    field_simp [hr_pos.ne']
  have hexp : (k : ℝ) * (1 / r + (Y.degree u : ℝ) / (r * (r - (m : ℝ)))) =
      (k : ℝ) / r + (k : ℝ) * ((Y.degree u : ℝ) / (r * (r - (m : ℝ)))) := by ring
  change x (.inr u) ≤ (k : ℝ) / r + 2 * (k : ℝ) * (m : ℝ) / r ^ 2
  linarith [hinr_ub u]

private lemma sq_add_two_mul_le {k m : ℕ} {r : ℝ} (hk : 1 ≤ k) (hr_pos : 0 < r)
    (h2m : 2 * (m : ℝ) ≤ r) :
    ((k : ℝ) / r + 2 * (k : ℝ) * (m : ℝ) / r ^ 2) ^ 2 ≤
      ((k : ℝ) / r) ^ 2 * (1 + 6 * (m : ℝ) / r) := by
  set a : ℝ := (k : ℝ) / r
  set δ : ℝ := 2 * (k : ℝ) * (m : ℝ) / r ^ 2
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have ha_pos : 0 < a := by positivity
  have hδ_nn : 0 ≤ δ := by positivity
  have hδ_le_a : δ ≤ a := by
    calc δ = a * (2 * (m : ℝ) / r) := by dsimp only [a, δ]; field_simp [hr_pos.ne']
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left ((div_le_one hr_pos).mpr h2m) ha_pos.le
      _ = a := mul_one a
  have h3 : (a + δ) ^ 2 ≤ a ^ 2 + 3 * a * δ := by nlinarith
  have heq : a ^ 2 + 3 * a * δ = a ^ 2 * (1 + 6 * (m : ℝ) / r) := by
    dsimp only [a, δ]; field_simp [hr_pos.ne']; ring
  linarith

/-- **Case (e) Rayleigh edge-deficit bound (`main2.tex` lines 452–457)**:
if `λ₁(K_k + X) ≤ λ₁(K_k + Y)`, every vertex of `Y` has degree at most `m`, and
`k + 2 m < λ₁(K_k + Y)`, then `e(X) - e(Y) ≤ 6 m e(Y) / λ₁(K_k + Y)`. -/
theorem card_edgeFinset_sub_le_of_join_spectral_ge {U : Type*} [Fintype U] {k m : ℕ} (hk : 1 ≤ k)
    (Y X : SimpleGraph U) [DecidableRel Y.Adj] [DecidableRel X.Adj]
    (hdeg : ∀ u : U, Y.degree u ≤ m)
    (hr_gt : (k : ℝ) + 2 * (m : ℝ) < ((⊤ : SimpleGraph (Fin k)).join Y).adjSpectralRadius)
    (hspec : ((⊤ : SimpleGraph (Fin k)).join X).adjSpectralRadius ≤
      ((⊤ : SimpleGraph (Fin k)).join Y).adjSpectralRadius) :
    (X.edgeFinset.card : ℝ) - (Y.edgeFinset.card : ℝ) ≤
      6 * (m : ℝ) * (Y.edgeFinset.card : ℝ) /
        ((⊤ : SimpleGraph (Fin k)).join Y).adjSpectralRadius := by
  set H_Y := (⊤ : SimpleGraph (Fin k)).join Y
  set H_X := (⊤ : SimpleGraph (Fin k)).join X
  set r := H_Y.adjSpectralRadius
  have : Nonempty (Fin k ⊕ U) := ⟨.inl ⟨0, hk⟩⟩
  obtain ⟨x, z, hx_nn, hx_le, hxz, heig⟩ := exists_maxNorm_eigenvector_adjSpectralRadius H_Y
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hr_pos : 0 < r := by linarith
  obtain ⟨hinl, hinr_lb, _, hinr_ub⟩ := perron_bounds_of_join_top hk Y hdeg (by linarith)
    hx_nn hx_le hxz heig
  have hx_ne : x ≠ 0 := fun h0 ↦ by
    have : x (.inl ⟨0, hk⟩) = 0 := congrFun h0 (.inl ⟨0, hk⟩)
    linarith [hinl ⟨0, hk⟩]
  have hquad_le : x ⬝ᵥ ((H_X.adjMatrix ℝ - H_Y.adjMatrix ℝ) *ᵥ x) ≤ 0 := by
    by_contra! hpos
    exact (adjSpectralRadius_lt_of_quad_sub_pos hx_ne heig hpos).not_ge hspec
  set a : ℝ := (k : ℝ) / r
  set δ : ℝ := 2 * (k : ℝ) * (m : ℝ) / r ^ 2
  have ha_pos : 0 < a := by positivity
  have hub_aδ : ∀ u : U, (x ∘ Sum.inr) u ≤ a + δ :=
    join_inr_le_add_two_mul hr_pos (by linarith) hdeg hinr_ub
  have hX_q := two_mul_card_edgeFinset_mul_sq_le_dotProduct X (y := x ∘ Sum.inr) ha_pos.le
    fun u ↦ hinr_lb u
  have hY_q := dotProduct_le_two_mul_card_edgeFinset_mul_sq Y (y := x ∘ Sum.inr)
    (fun u ↦ hx_nn (.inr u)) hub_aδ
  have hsq_ub : (a + δ) ^ 2 ≤ a ^ 2 * (1 + 6 * (m : ℝ) / r) :=
    sq_add_two_mul_le hk hr_pos (by linarith)
  have hY_q' : (x ∘ Sum.inr) ⬝ᵥ (Y.adjMatrix ℝ *ᵥ (x ∘ Sum.inr)) ≤
      2 * (Y.edgeFinset.card : ℝ) * (a ^ 2 * (1 + 6 * (m : ℝ) / r)) :=
    hY_q.trans (mul_le_mul_of_nonneg_left hsq_ub (by positivity))
  rw [dotProduct_join_sub_join_mulVec, sub_self, Matrix.zero_mulVec, dotProduct_zero, zero_add,
    Matrix.sub_mulVec, dotProduct_sub] at hquad_le
  have hdiff_le : 2 * (X.edgeFinset.card : ℝ) * a ^ 2 -
      2 * (Y.edgeFinset.card : ℝ) * (a ^ 2 * (1 + 6 * (m : ℝ) / r)) ≤ 0 := by linarith
  have hmul_le : 2 * a ^ 2 *
      ((X.edgeFinset.card : ℝ) - (Y.edgeFinset.card : ℝ) * (1 + 6 * (m : ℝ) / r)) ≤ 0 := by
    have hring : 2 * a ^ 2 *
        ((X.edgeFinset.card : ℝ) - (Y.edgeFinset.card : ℝ) * (1 + 6 * (m : ℝ) / r)) =
        2 * (X.edgeFinset.card : ℝ) * a ^ 2 -
          2 * (Y.edgeFinset.card : ℝ) * (a ^ 2 * (1 + 6 * (m : ℝ) / r)) := by ring
    linarith
  have hinner : (X.edgeFinset.card : ℝ) - (Y.edgeFinset.card : ℝ) * (1 + 6 * (m : ℝ) / r) ≤ 0 :=
    nonpos_of_mul_nonpos_right hmul_le (by positivity)
  have hrew : (Y.edgeFinset.card : ℝ) * (1 + 6 * (m : ℝ) / r) =
      (Y.edgeFinset.card : ℝ) + 6 * (m : ℝ) * (Y.edgeFinset.card : ℝ) / r := by ring
  linarith

/-- **Bounded-edit strict spectral monotonicity (`main2.tex` lines 483–486)**:
if `Y, Z : SimpleGraph U` satisfy `∀ u, Y.degree u ≤ m`, `edgeEditDist Y Z ≤ B`,
`Y.edgeFinset.card < Z.edgeFinset.card`, and `(6 m B + k + 2 m + 1) ^ 2 ≤ Fintype.card U`,
then `λ₁(K_k + Y) < λ₁(K_k + Z)`. -/
theorem adjSpectralRadius_join_lt_of_edgeEditDist_le {U : Type*} [Fintype U] [DecidableEq U]
    {k m B : ℕ} (hk : 1 ≤ k) (Y Z : SimpleGraph U) [DecidableRel Y.Adj] [DecidableRel Z.Adj]
    (hdeg : ∀ u : U, Y.degree u ≤ m) (hdist : edgeEditDist Y Z ≤ B)
    (hlt_edges : Y.edgeFinset.card < Z.edgeFinset.card)
    (hcard_U : (6 * m * B + k + 2 * m + 1) ^ 2 ≤ Fintype.card U) :
    ((⊤ : SimpleGraph (Fin k)).join Y).adjSpectralRadius <
      ((⊤ : SimpleGraph (Fin k)).join Z).adjSpectralRadius := by
  set H_Y := (⊤ : SimpleGraph (Fin k)).join Y
  set H_Z := (⊤ : SimpleGraph (Fin k)).join Z
  set r := H_Y.adjSpectralRadius
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hr_ge : (6 * (m : ℝ) * (B : ℝ) + (k : ℝ) + 2 * (m : ℝ) + 1) ≤ r := by
    have hU : (6 * (m : ℝ) * (B : ℝ) + (k : ℝ) + 2 * (m : ℝ) + 1) ^ 2 ≤
        (k : ℝ) * (Fintype.card U : ℝ) := by
      have h1 : (6 * (m : ℝ) * (B : ℝ) + (k : ℝ) + 2 * (m : ℝ) + 1) ^ 2 ≤
          (Fintype.card U : ℝ) := by exact_mod_cast hcard_U
      nlinarith
    have hsqrt : 6 * (m : ℝ) * (B : ℝ) + (k : ℝ) + 2 * (m : ℝ) + 1 ≤
        Real.sqrt ((k : ℝ) * (Fintype.card U : ℝ)) := by
      rw [← Real.sqrt_sq
        (by positivity : 0 ≤ 6 * (m : ℝ) * (B : ℝ) + (k : ℝ) + 2 * (m : ℝ) + 1)]
      exact Real.sqrt_le_sqrt hU
    exact hsqrt.trans (adjSpectralRadius_join_top_ge_sqrt k Y)
  have hr_pos : 0 < r := by
    linarith [mul_nonneg hm_nn (Nat.cast_nonneg (α := ℝ) B)]
  have h2m_le : 2 * (m : ℝ) ≤ r := by
    linarith [mul_nonneg hm_nn (Nat.cast_nonneg (α := ℝ) B)]
  have : Nonempty (Fin k ⊕ U) := ⟨.inl ⟨0, hk⟩⟩
  obtain ⟨x, z, hx_nn, hx_le, hxz, heig⟩ := exists_maxNorm_eigenvector_adjSpectralRadius H_Y
  obtain ⟨hinl, hinr_lb, _, hinr_ub⟩ := perron_bounds_of_join_top hk Y hdeg
    (by linarith [mul_nonneg hm_nn (Nat.cast_nonneg (α := ℝ) B)]) hx_nn hx_le hxz heig
  have hx_ne : x ≠ 0 := fun h0 ↦ by
    have : x (.inl ⟨0, hk⟩) = 0 := congrFun h0 (.inl ⟨0, hk⟩)
    linarith [hinl ⟨0, hk⟩]
  set a : ℝ := (k : ℝ) / r
  set δ : ℝ := 2 * (k : ℝ) * (m : ℝ) / r ^ 2
  have ha_pos : 0 < a := by positivity
  have hub_aδ : ∀ u : U, (x ∘ Sum.inr) u ≤ a + δ :=
    join_inr_le_add_two_mul hr_pos h2m_le hdeg hinr_ub
  have hsq_ub : (a + δ) ^ 2 ≤ a ^ 2 * (1 + 6 * (m : ℝ) / r) :=
    sq_add_two_mul_le hk hr_pos h2m_le
  set t := (Z.edgeFinset \ Y.edgeFinset).card
  set s := (Y.edgeFinset \ Z.edgeFinset).card
  have hs_le_B : s ≤ B := by
    rw [edgeEditDist_def] at hdist
    refine (Finset.card_le_card fun e he ↦ ?_).trans hdist
    exact Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp he))
  have hs_lt_t : s + 1 ≤ t := by
    have hY_c := Finset.card_sdiff_add_card_inter Y.edgeFinset Z.edgeFinset
    have hZ_c := Finset.card_sdiff_add_card_inter Z.edgeFinset Y.edgeFinset
    rw [Finset.inter_comm] at hZ_c
    omega
  have hadd_lb : (t : ℝ) * a ^ 2 ≤ ∑ e ∈ Z.edgeFinset \ Y.edgeFinset,
      Sym2.lift ⟨fun u v ↦ (x ∘ Sum.inr) u * (x ∘ Sum.inr) v, fun _ _ ↦ mul_comm _ _⟩ e := by
    calc (t : ℝ) * a ^ 2
        = ∑ _e ∈ Z.edgeFinset \ Y.edgeFinset, a ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun e _ ↦ by
          induction e using Sym2.ind with | _ u v =>
          simp only [Sym2.lift_mk, Function.comp_apply]
          have := mul_le_mul (hinr_lb u) (hinr_lb v) ha_pos.le (ha_pos.le.trans (hinr_lb u))
          linarith
  have hdel_ub : ∑ e ∈ Y.edgeFinset \ Z.edgeFinset,
      Sym2.lift ⟨fun u v ↦ (x ∘ Sum.inr) u * (x ∘ Sum.inr) v, fun _ _ ↦ mul_comm _ _⟩ e ≤
        (s : ℝ) * (a ^ 2 * (1 + 6 * (m : ℝ) / r)) := by
    calc ∑ e ∈ Y.edgeFinset \ Z.edgeFinset,
            Sym2.lift ⟨fun u v ↦ (x ∘ Sum.inr) u * (x ∘ Sum.inr) v, fun _ _ ↦ mul_comm _ _⟩ e
        ≤ ∑ _e ∈ Y.edgeFinset \ Z.edgeFinset, (a + δ) ^ 2 :=
          Finset.sum_le_sum fun e _ ↦ by
            induction e using Sym2.ind with | _ u v =>
            simp only [Sym2.lift_mk]
            have := mul_le_mul (hub_aδ u) (hub_aδ v) (hx_nn (.inr v))
              ((hx_nn (.inr u)).trans (hub_aδ u))
            linarith
      _ = (s : ℝ) * (a + δ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (s : ℝ) * (a ^ 2 * (1 + 6 * (m : ℝ) / r)) :=
          mul_le_mul_of_nonneg_left hsq_ub (Nat.cast_nonneg _)
  have hquad_pos : 0 < x ⬝ᵥ ((H_Z.adjMatrix ℝ - H_Y.adjMatrix ℝ) *ᵥ x) := by
    rw [dotProduct_join_sub_join_mulVec, sub_self, Matrix.zero_mulVec, dotProduct_zero, zero_add,
      dotProduct_adjMatrix_sub_mulVec_self_eq_two_mul_sum_sdiff_edgeFinset Y Z (x ∘ Sum.inr)]
    have hts : (1 : ℝ) ≤ (t : ℝ) - (s : ℝ) := by
      have : (s : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast hs_lt_t
      linarith
    have hsB : (s : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr hs_le_B
    have h6mB : 6 * (m : ℝ) * (s : ℝ) / r < 1 := by
      rw [div_lt_one hr_pos]
      have h1 : 6 * (m : ℝ) * (s : ℝ) ≤ 6 * (m : ℝ) * (B : ℝ) :=
        mul_le_mul_of_nonneg_left hsB (by positivity)
      linarith
    have hinner_pos : 0 < ((t : ℝ) - (s : ℝ)) - 6 * (m : ℝ) * (s : ℝ) / r := by linarith
    have hprod_pos : 0 < 2 * a ^ 2 * (((t : ℝ) - (s : ℝ)) - 6 * (m : ℝ) * (s : ℝ) / r) :=
      mul_pos (by positivity) hinner_pos
    have hring : 2 * a ^ 2 * (((t : ℝ) - (s : ℝ)) - 6 * (m : ℝ) * (s : ℝ) / r) =
        2 * ((t : ℝ) * a ^ 2 - (s : ℝ) * (a ^ 2 * (1 + 6 * (m : ℝ) / r))) := by ring
    linarith
  exact adjSpectralRadius_lt_of_quad_sub_pos hx_ne heig hquad_pos

/-- Isomorphism-invariant wrapper for `adjSpectralRadius_join_lt_of_edgeEditDist_le`. -/
theorem adjSpectralRadius_join_lt_of_iso_edgeEditDist_le {U₁ U₂ W : Type*}
    [Fintype U₁] [Fintype U₂] [Fintype W] [DecidableEq W]
    {k m B : ℕ} (hk : 1 ≤ k) (Y : SimpleGraph U₁) (Z : SimpleGraph U₂)
    [DecidableRel Y.Adj] [DecidableRel Z.Adj]
    {Y' Z' : SimpleGraph W} [DecidableRel Y'.Adj] [DecidableRel Z'.Adj]
    (eY : Y ≃g Y') (eZ : Z ≃g Z')
    (hdeg : ∀ u : U₁, Y.degree u ≤ m) (hdist : edgeEditDist Y' Z' ≤ B)
    (hlt_edges : Y.edgeFinset.card < Z.edgeFinset.card)
    (hcard_W : (6 * m * B + k + 2 * m + 1) ^ 2 ≤ Fintype.card W) :
    ((⊤ : SimpleGraph (Fin k)).join Y).adjSpectralRadius <
      ((⊤ : SimpleGraph (Fin k)).join Z).adjSpectralRadius := by
  have hdeg' : ∀ w : W, Y'.degree w ≤ m := fun w ↦ by
    rw [← eY.symm.degree_eq w]; exact hdeg (eY.symm w)
  have hlt' : Y'.edgeFinset.card < Z'.edgeFinset.card := by
    rwa [← eY.card_edgeFinset_eq, ← eZ.card_edgeFinset_eq]
  have h1 := (joinIsoCongr' (Iso.refl : (⊤ : SimpleGraph (Fin k)) ≃g ⊤) eY).adjSpectralRadius_eq
  have h2 := (joinIsoCongr' (Iso.refl : (⊤ : SimpleGraph (Fin k)) ≃g ⊤) eZ).adjSpectralRadius_eq
  rw [h1, h2]
  exact adjSpectralRadius_join_lt_of_edgeEditDist_le hk Y' Z' hdeg' hdist hlt' hcard_W

end Papers.arxiv_2401_07266
