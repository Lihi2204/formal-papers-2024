module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masataka Watanabe, "On perturbation around
   closed exclusion processes", arXiv:2406.02675 (v1), https://arxiv.org/abs/2406.02675v1, DOI:
   https://doi.org/10.21468/SciPostPhys.17.3.092. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_02675.PerturbationTheory

/-!
# Closed ASEP Stationarity, $q$-Binomial Normalization, and Open ASEP(-LK) General-$q$ Rates

Formalization of the particle-number conservation and Bethe-ansatz sector stationary states of the
closed asymmetric simple exclusion process (Section 2.2), proof of the Sato--Nishinari conjecture
for the closed ASEP with infinitesimal homogeneous Langmuir kinetics (eq. (2.9), Corollary 1),
boundary site occupation densities and the four-sector boundary decomposition (Section 4), and
explicit general-$q$ sector adsorption/desorption rates $A_N, B_N$, sector weights $p_N$,
leading-order stationary state, and terminating ${}_2\phi_0$ basic hypergeometric partition
function for the open ASEP with and without Langmuir kinetics (Section 4.1--4.2) from Masataka
Watanabe, *On perturbation around closed exclusion processes* (`arXiv:2406.02675v1`).

## Main declarations

- `Papers.arxiv_2406_02675.asepBondOp_maps_sector`,
  `Papers.arxiv_2406_02675.stateInner_leftSectorVec_asepBondOp`,
  `Papers.arxiv_2406_02675.asepBondOp_isParticleConservingMarkov`,
  `Papers.arxiv_2406_02675.closedASEPGenerator_isParticleConservingMarkov`: invariance of the
  $N$-particle sectors $W_N$ and probability conservation $\langle L_N \vert M_0 \psi \rangle = 0$
  for each nearest-neighbor hopping operator $M_{i,i+1}$ and the total closed ASEP generator
  $M_0 = \sum_{i=1}^{L-1} M_{i,i+1}$.
- `Papers.arxiv_2406_02675.choose_two_le_sum_compl_val`,
  `Papers.arxiv_2406_02675.asepExponent_insert_erase_bond`,
  `Papers.arxiv_2406_02675.asepUnnormWeight_insert_erase_bond`,
  `Papers.arxiv_2406_02675.asepBondOp_asepUnnormWeight`,
  `Papers.arxiv_2406_02675.asepBondOp_closedASEPStationary`,
  `Papers.arxiv_2406_02675.closedASEPGenerator_closedASEPStationary`: combinatorics of the
  Bethe-ansatz exponent $\sum_{j=1}^N (L - j + 1 - n_j)$, bondwise detailed balance
  $M_{i,i+1} \lvert S_N \rangle = 0$, and stationarity $M_0 \lvert S_N \rangle = 0$.
- `Papers.arxiv_2406_02675.asepExponent_map_succEmb`,
  `Papers.arxiv_2406_02675.asepExponent_insert_zero_map_succEmb`,
  `Papers.arxiv_2406_02675.asepExponent_map_castSuccEmb`,
  `Papers.arxiv_2406_02675.asepExponent_insert_last_map_castSuccEmb`,
  `Papers.arxiv_2406_02675.sum_asepUnnormWeight_eq_qBinom`,
  `Papers.arxiv_2406_02675.qBinom_pos_of_nonneg`,
  `Papers.arxiv_2406_02675.closedASEPStationary_isSectorStationaryFamily`,
  `Papers.arxiv_2406_02675.closedASEPStationary_isSectorStationaryFamily_of_nonneg`,
  `Papers.arxiv_2406_02675.closedASEP_leadingStationaryState_homogeneous`: boundary peeling of
  the Bethe-ansatz exponent, $q$-binomial partition sum
  $\sum_{(n)_N} q^{\sum_{j=1}^N (L - j + 1 - n_j)} = \genfrac{[}{]}{0pt}{}{L}{N}_q$, verification
  of `IsSectorStationaryFamily` for `closedASEPStationary`, and the Sato--Nishinari conjecture for
  the closed ASEP with homogeneous Langmuir kinetics.
- `Papers.arxiv_2406_02675.sum_asepUnnormWeight_filter_zero_mem`,
  `Papers.arxiv_2406_02675.sum_asepUnnormWeight_filter_last_mem`,
  `Papers.arxiv_2406_02675.qBinom_pred_div_qBinom`,
  `Papers.arxiv_2406_02675.siteOccupation_zero_closedASEPStationary`,
  `Papers.arxiv_2406_02675.siteOccupation_last_closedASEPStationary`,
  `Papers.arxiv_2406_02675.boundarySectorRate`,
  `Papers.arxiv_2406_02675.sectorAdsorptionRate_eq_sum_boundarySectorRate`,
  `Papers.arxiv_2406_02675.boundarySectorRate_closedASEP_openASEPLKAlpha`: boundary occupation
  expectations $\langle \tau_1 \rangle_N = q^{L-N} \frac{1 - q^N}{1 - q^L}$ and
  $\langle \tau_L \rangle_N = \frac{1 - q^N}{1 - q^L}$ and the four-sector boundary decomposition
  $A_N = A_N^{0,0} + A_N^{0,1} + A_N^{1,0} + A_N^{1,1}$.
- `Papers.arxiv_2406_02675.sum_openASEPLKAlpha`,
  `Papers.arxiv_2406_02675.sum_openASEPLKBeta`,
  `Papers.arxiv_2406_02675.openASEPLKFull_sectorAdsorptionRate`,
  `Papers.arxiv_2406_02675.openASEPLKFull_sectorDesorptionRate`,
  `Papers.arxiv_2406_02675.openASEPLK_sectorAdsorptionRate`,
  `Papers.arxiv_2406_02675.openASEPLK_sectorDesorptionRate`,
  `Papers.arxiv_2406_02675.openASEP_sectorAdsorptionRate`,
  `Papers.arxiv_2406_02675.openASEP_sectorDesorptionRate`,
  `Papers.arxiv_2406_02675.openASEP_sectorWeight`,
  `Papers.arxiv_2406_02675.openASEP_leadingStationaryState`,
  `Papers.arxiv_2406_02675.openASEP_leadingStationaryState_apply`,
  `Papers.arxiv_2406_02675.sum_pow_mul_qBinom_eq_basicHypergeom`: general-$q$ open ASEP(-LK)
  sector rates $A_N$ and $B_N$, open ASEP sector weights
  $p_N = (\alpha / \beta)^N \genfrac{[}{]}{0pt}{}{L}{N}_q$, leading-order stationary state, and
  terminating ${}_2\phi_0$ basic hypergeometric representation of the normalization sum.

## Source correspondence

- `scipost.tex` (`arXiv:2406.02675v1`):
  - Section 2.2, eq. (2.6)–(2.9).
  - Section 3, Corollary 1.
  - Section 4, eq. (4.3)–(4.16) and eq. (4.22)–(4.23).

## Formalization Notes

- In Section 4.1, eq. (4.15), the right-hand side writes $q^{-N}$ and $(\alpha / \beta) q^N$ inside
  ${}_2\phi_0$ while $N$ is the summation dummy index on the left-hand side
  $\sum_{N=0}^L (\alpha / \beta)^N \genfrac{[}{]}{0pt}{}{L}{N}_q$; the upper parameter and argument
  depend on the system size $L$, namely
  ${}_2\phi_0(q^{-L}, 0; -; q, (\alpha / \beta) q^L)$, proved in
  `sum_pow_mul_qBinom_eq_basicHypergeom`.
-/

@[expose] public section

namespace Papers.arxiv_2406_02675

noncomputable section

/-! ### Particle-number conservation of the closed ASEP generator -/

/-- Pointwise evaluation of the local closed ASEP bond hopping operator `asepBondOp L q i`. -/
@[simp, grind =]
theorem asepBondOp_apply (L : ℕ) (q : ℝ) (i : Fin (L - 1))
    (ψ : StateSpace L) (s : Finset (Fin L)) :
    asepBondOp L q i ψ s =
      if bondLeftSite L i ∉ s ∧ bondRightSite L i ∈ s then
        -q * ψ s + ψ (insert (bondLeftSite L i) (s.erase (bondRightSite L i)))
      else if bondLeftSite L i ∈ s ∧ bondRightSite L i ∉ s then
        q * ψ (insert (bondRightSite L i) (s.erase (bondLeftSite L i))) - ψ s
      else 0 := rfl

@[simp, grind =]
theorem bondLeftSite_val (L : ℕ) (i : Fin (L - 1)) : (bondLeftSite L i).1 = i.1 := rfl

@[simp, grind =]
theorem bondRightSite_val (L : ℕ) (i : Fin (L - 1)) : (bondRightSite L i).1 = i.1 + 1 := rfl

theorem closedASEPGenerator_def (L : ℕ) (q : ℝ) :
    closedASEPGenerator L q = ∑ i : Fin (L - 1), asepBondOp L q i := rfl

@[simp, grind =]
theorem openASEPLKAlpha_apply (L : ℕ) (α a δ : ℝ) (i : Fin L) :
    openASEPLKAlpha L α a δ i =
      if i.1 = 0 then α else if i.1 + 1 = L then δ else a := rfl

@[simp, grind =]
theorem openASEPLKBeta_apply (L : ℕ) (γ b β : ℝ) (i : Fin L) :
    openASEPLKBeta L γ b β i =
      if i.1 = 0 then γ else if i.1 + 1 = L then β else b := rfl

private theorem card_insert_erase_of_notMem_of_mem {α : Type*} [DecidableEq α]
    {s : Finset α} {u v : α} (hu : u ∉ s) (hv : v ∈ s) :
    (insert u (s.erase v)).card = s.card := by
  have hu' : u ∉ s.erase v := fun h ↦ hu (Finset.mem_of_mem_erase h)
  have hpos : 1 ≤ s.card := Finset.card_pos.mpr ⟨v, hv⟩
  rw [Finset.card_insert_of_notMem hu', Finset.card_erase_of_mem hv, Nat.sub_add_cancel hpos]

private theorem insert_erase_insert_erase {α : Type*} [DecidableEq α]
    {s : Finset α} {u v : α} (hu : u ∉ s) (hv : v ∈ s) :
    insert v ((insert u (s.erase v)).erase u) = s := by
  have hu' : u ∉ s.erase v := fun h ↦ hu (Finset.mem_of_mem_erase h)
  rw [Finset.erase_insert hu', Finset.insert_erase hv]

/-- Each nearest-neighbor closed ASEP bond operator $M_{i,i+1}$ preserves every $N$-particle
superselection sector $W_N$. -/
theorem asepBondOp_maps_sector (L : ℕ) (q : ℝ) (i : Fin (L - 1)) (N : ℕ)
    {ψ : StateSpace L} (hψ : ψ ∈ sectorSubmodule L N) :
    asepBondOp L q i ψ ∈ sectorSubmodule L N := by
  rw [mem_sectorSubmodule_iff] at hψ ⊢
  intro s hs
  rw [asepBondOp_apply]
  split_ifs with h1 h2
  · have hcard : (insert (bondLeftSite L i) (s.erase (bondRightSite L i))).card ≠ N := by
      rw [card_insert_erase_of_notMem_of_mem h1.1 h1.2]; exact hs
    rw [hψ s hs, hψ _ hcard]; ring
  · have hcard : (insert (bondRightSite L i) (s.erase (bondLeftSite L i))).card ≠ N := by
      rw [card_insert_erase_of_notMem_of_mem h2.2 h2.1]; exact hs
    rw [hψ s hs, hψ _ hcard]; ring
  · rfl

/-- Each nearest-neighbor closed ASEP bond operator $M_{i,i+1}$ has vanishing column sums on every
$N$-particle sector: $\langle L_N \vert M_{i,i+1} \psi \rangle = 0$. -/
theorem stateInner_leftSectorVec_asepBondOp (L : ℕ) (q : ℝ) (i : Fin (L - 1)) (N : ℕ)
    (ψ : StateSpace L) :
    stateInner (leftSectorVec L N) (asepBondOp L q i ψ) = 0 := by
  rw [stateInner_leftSectorVec]
  set u := bondLeftSite L i
  set v := bondRightSite L i
  have huv : u ≠ v := bondLeftSite_ne_bondRightSite L i
  have hsplit :
      (∑ s ∈ sectorFinset L N, asepBondOp L q i ψ s) =
      (∑ s ∈ (sectorFinset L N).filter (fun s ↦ u ∉ s ∧ v ∈ s),
        (-q * ψ s + ψ (insert u (s.erase v)))) +
      (∑ t ∈ (sectorFinset L N).filter (fun t ↦ u ∈ t ∧ v ∉ t),
        (q * ψ (insert v (t.erase u)) - ψ t)) := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [asepBondOp_apply]
    by_cases h1 : u ∉ s ∧ v ∈ s
    · simp only [u, v, h1.1, h1.2, not_false_eq_true, not_true_eq_false, and_self,
        ↓reduceIte, add_zero]
    · by_cases h2 : u ∈ s ∧ v ∉ s
      · simp only [u, v, h2.1, h2.2, not_true_eq_false, not_false_eq_true, and_self,
          ↓reduceIte, zero_add]
      · simp only [u, v, h1, h2, ↓reduceIte, add_zero]
  rw [hsplit]
  have hbij :
      (∑ t ∈ (sectorFinset L N).filter (fun t ↦ u ∈ t ∧ v ∉ t),
        (q * ψ (insert v (t.erase u)) - ψ t)) =
      ∑ s ∈ (sectorFinset L N).filter (fun s ↦ u ∉ s ∧ v ∈ s),
        (q * ψ s - ψ (insert u (s.erase v))) := by
    refine Finset.sum_nbij' (fun t ↦ insert v (t.erase u)) (fun s ↦ insert u (s.erase v))
      ?_ ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, mem_sectorFinset] at ht ⊢
      refine ⟨(card_insert_erase_of_notMem_of_mem ht.2.2 ht.2.1).trans ht.1, ?_,
        Finset.mem_insert_self v (t.erase u)⟩
      simp [Finset.mem_insert, huv]
    · intro s hs
      simp only [Finset.mem_filter, mem_sectorFinset] at hs ⊢
      refine ⟨(card_insert_erase_of_notMem_of_mem hs.2.1 hs.2.2).trans hs.1,
        Finset.mem_insert_self u (s.erase v), ?_⟩
      simp [Finset.mem_insert, Ne.symm huv]
    · intro t ht
      simp only [Finset.mem_filter] at ht
      exact insert_erase_insert_erase ht.2.2 ht.2.1
    · intro s hs
      simp only [Finset.mem_filter] at hs
      exact insert_erase_insert_erase hs.2.1 hs.2.2
    · intro t ht
      simp only [Finset.mem_filter] at ht
      rw [insert_erase_insert_erase ht.2.2 ht.2.1]
  rw [hbij, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  ring

/-- Each nearest-neighbor closed ASEP bond operator $M_{i,i+1}$ is a particle-number conserving
Markov operator. -/
theorem asepBondOp_isParticleConservingMarkov (L : ℕ) (q : ℝ) (i : Fin (L - 1)) :
    IsParticleConservingMarkov L (asepBondOp L q i) where
  maps_sector N _ hψ := asepBondOp_maps_sector L q i N hψ
  left_zero N ψ := stateInner_leftSectorVec_asepBondOp L q i N ψ

/-- The total closed ASEP generator $M_0 = \sum_{i=1}^{L-1} M_{i,i+1}$ preserves every $N$-particle
superselection sector $W_N$. -/
theorem closedASEPGenerator_maps_sector (L : ℕ) (q : ℝ) (N : ℕ)
    {ψ : StateSpace L} (hψ : ψ ∈ sectorSubmodule L N) :
    closedASEPGenerator L q ψ ∈ sectorSubmodule L N := by
  rw [closedASEPGenerator_def, LinearMap.sum_apply]
  exact Submodule.sum_mem (sectorSubmodule L N) fun i _ ↦ asepBondOp_maps_sector L q i N hψ

/-- The total closed ASEP generator $M_0$ annihilates every left sector eigenvector:
$\langle L_N \vert M_0 \psi \rangle = 0$. -/
theorem stateInner_leftSectorVec_closedASEPGenerator (L : ℕ) (q : ℝ) (N : ℕ)
    (ψ : StateSpace L) :
    stateInner (leftSectorVec L N) (closedASEPGenerator L q ψ) = 0 := by
  rw [closedASEPGenerator_def, LinearMap.sum_apply, stateInner_sum_right]
  exact Finset.sum_eq_zero fun i _ ↦ stateInner_leftSectorVec_asepBondOp L q i N ψ

/-- The closed ASEP Markov generator $M_0 = \sum_{i=1}^{L-1} M_{i,i+1}$ is particle-number
conserving (`IsParticleConservingMarkov`). -/
theorem closedASEPGenerator_isParticleConservingMarkov (L : ℕ) (q : ℝ) :
    IsParticleConservingMarkov L (closedASEPGenerator L q) where
  maps_sector N _ hψ := closedASEPGenerator_maps_sector L q N hψ
  left_zero N ψ := stateInner_leftSectorVec_closedASEPGenerator L q N ψ

/-! ### Combinatorics of `asepExponent`, boundary peeling, and detailed balance -/

private theorem choose_two_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right, add_comm]

private theorem sum_compl_val_map_castSuccEmb (L : ℕ) (t : Finset (Fin L)) :
    (∑ x ∈ t.map Fin.castSuccEmb, (L - x.1)) = (∑ i ∈ t, (L - 1 - i.1)) + t.card := by
  rw [Finset.sum_map, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change L - i.1 = L - 1 - i.1 + 1
  have hi : i.1 < L := i.2
  omega

private theorem last_notMem_map_castSuccEmb (L : ℕ) (t : Finset (Fin L)) :
    Fin.last L ∉ t.map Fin.castSuccEmb := by
  simp only [Finset.mem_map, not_exists, not_and]
  intro i _
  exact Fin.castSucc_ne_last i

private theorem sum_compl_val_insert_last_map_castSuccEmb (L : ℕ) (t : Finset (Fin L)) :
    (∑ x ∈ insert (Fin.last L) (t.map Fin.castSuccEmb), (L - x.1)) =
      (∑ i ∈ t, (L - 1 - i.1)) + t.card := by
  rw [Finset.sum_insert (last_notMem_map_castSuccEmb L t)]
  change (L - L) + (∑ x ∈ t.map Fin.castSuccEmb, (L - x.1)) = _
  rw [Nat.sub_self, zero_add, sum_compl_val_map_castSuccEmb]

private theorem map_castSuccEmb_filter_eq_erase_last (L : ℕ) (s : Finset (Fin (L + 1))) :
    (Finset.univ.filter (fun i : Fin L ↦ i.castSucc ∈ s)).map Fin.castSuccEmb =
      s.erase (Fin.last L) := by
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
    Fin.coe_castSuccEmb]
  induction x using Fin.lastCases with
  | last =>
    simp only [ne_eq, not_true_eq_false, false_and, iff_false, not_exists, not_and]
    intro i _
    exact Fin.castSucc_ne_last i
  | cast i =>
    simp [Fin.castSucc_ne_last]

/-- For every subset `s : Finset (Fin L)`,
$\binom{\lvert s \rvert}{2} \le \sum_{i \in s} (L - 1 - i)$, ensuring that the Bethe-ansatz
exponent `asepExponent L s` is non-negative without truncation. -/
theorem choose_two_le_sum_compl_val (L : ℕ) (s : Finset (Fin L)) :
    s.card.choose 2 ≤ ∑ i ∈ s, (L - 1 - i.1) := by
  induction L with
  | zero =>
    have hs : s = ∅ := Finset.eq_empty_of_isEmpty s
    subst hs; simp
  | succ L ih =>
    set t : Finset (Fin L) := Finset.univ.filter (fun i : Fin L ↦ i.castSucc ∈ s)
    have hmap : t.map Fin.castSuccEmb = s.erase (Fin.last L) :=
      map_castSuccEmb_filter_eq_erase_last L s
    have iht := ih t
    by_cases hlast : Fin.last L ∈ s
    · have hs : s = insert (Fin.last L) (t.map Fin.castSuccEmb) := by
        rw [hmap, Finset.insert_erase hlast]
      rw [hs, Finset.card_insert_of_notMem (last_notMem_map_castSuccEmb L t),
        Finset.card_map, choose_two_succ]
      simp only [Nat.add_sub_cancel]
      rw [sum_compl_val_insert_last_map_castSuccEmb]; omega
    · have hs : s = t.map Fin.castSuccEmb := by
        rw [hmap, Finset.erase_eq_of_notMem hlast]
      rw [hs, Finset.card_map]
      simp only [Nat.add_sub_cancel]
      rw [sum_compl_val_map_castSuccEmb]; omega

/-- Adjacent-bond particle hop identity for `asepExponent`: hopping a particle left from
`v = bondRightSite L i` to `u = bondLeftSite L i` increases `asepExponent L` by $1$. -/
theorem asepExponent_insert_erase_bond (L : ℕ) (i : Fin (L - 1)) (s : Finset (Fin L))
    (hu : bondLeftSite L i ∉ s) (hv : bondRightSite L i ∈ s) :
    asepExponent L (insert (bondLeftSite L i) (s.erase (bondRightSite L i))) =
      asepExponent L s + 1 := by
  set u := bondLeftSite L i
  set v := bondRightSite L i
  have hu' : u ∉ s.erase v := fun h ↦ hu (Finset.mem_of_mem_erase h)
  have hsum_s : (∑ x ∈ s, (L - 1 - x.1)) = (L - 1 - v.1) + ∑ x ∈ s.erase v, (L - 1 - x.1) :=
    (Finset.add_sum_erase s (fun x ↦ L - 1 - x.1) hv).symm
  have hsum_ins :
      (∑ x ∈ insert u (s.erase v), (L - 1 - x.1)) =
        (L - 1 - u.1) + ∑ x ∈ s.erase v, (L - 1 - x.1) :=
    Finset.sum_insert hu'
  have huv_val : L - 1 - u.1 = (L - 1 - v.1) + 1 := by
    simp only [u, v, bondLeftSite_val, bondRightSite_val]; omega
  have hcard : (insert u (s.erase v)).card = s.card := card_insert_erase_of_notMem_of_mem hu hv
  have hle : s.card.choose 2 ≤ ∑ x ∈ s, (L - 1 - x.1) := choose_two_le_sum_compl_val L s
  rw [asepExponent_def, asepExponent_def, hcard, hsum_ins, huv_val]
  omega

/-- Adjacent-bond particle hop identity for `asepUnnormWeight`: hopping a particle left across bond
`i` multiplies the unnormalized Bethe-ansatz weight by $q$. -/
theorem asepUnnormWeight_insert_erase_bond (L : ℕ) (q : ℝ) (i : Fin (L - 1))
    (s : Finset (Fin L)) (hu : bondLeftSite L i ∉ s) (hv : bondRightSite L i ∈ s) :
    asepUnnormWeight L q (insert (bondLeftSite L i) (s.erase (bondRightSite L i))) =
      q * asepUnnormWeight L q s := by
  rw [asepUnnormWeight_def, asepUnnormWeight_def, asepExponent_insert_erase_bond L i s hu hv,
    pow_succ']

/-- Bondwise detailed balance for the unnormalized Bethe-ansatz weight vector:
$M_{i,i+1} (\mathrm{asepUnnormWeight}\,L\,q) = 0$ for every bond `i : Fin (L - 1)`. -/
theorem asepBondOp_asepUnnormWeight (L : ℕ) (q : ℝ) (i : Fin (L - 1)) :
    asepBondOp L q i (asepUnnormWeight L q) = 0 := by
  ext s
  rw [asepBondOp_apply, Pi.zero_apply]
  set u := bondLeftSite L i
  set v := bondRightSite L i
  have huv : u ≠ v := bondLeftSite_ne_bondRightSite L i
  split_ifs with h1 h2
  · rw [asepUnnormWeight_insert_erase_bond L q i s h1.1 h1.2]; ring
  · set s' := insert v (s.erase u)
    have hu' : u ∉ s' := by simp [s', Finset.mem_insert, huv]
    have hv' : v ∈ s' := Finset.mem_insert_self v (s.erase u)
    have hs' : insert u (s'.erase v) = s := insert_erase_insert_erase h2.2 h2.1
    have hw := asepUnnormWeight_insert_erase_bond L q i s' hu' hv'
    rw [hs'] at hw
    rw [hw]; ring
  · rfl

/-- Bondwise detailed balance for the $N$-particle Bethe-ansatz stationary state:
$M_{i,i+1} \lvert S_N \rangle = 0$ for every bond `i : Fin (L - 1)`. -/
theorem asepBondOp_closedASEPStationary (L : ℕ) (q : ℝ) (N : ℕ) (i : Fin (L - 1)) :
    asepBondOp L q i (closedASEPStationary L q N) = 0 := by
  ext s
  have hzero := congrFun (asepBondOp_asepUnnormWeight L q i) s
  rw [asepBondOp_apply, Pi.zero_apply] at hzero ⊢
  split_ifs with h1 h2
  · simp only [h1.1, h1.2, not_false_eq_true, and_self, ↓reduceIte] at hzero
    have hcard : (insert (bondLeftSite L i) (s.erase (bondRightSite L i))).card = s.card :=
      card_insert_erase_of_notMem_of_mem h1.1 h1.2
    simp only [closedASEPStationary_apply, hcard]
    split_ifs with hs
    · linear_combination (QAnalogue.qBinom q L N)⁻¹ * hzero
    · ring
  · simp only [h2.1, h2.2, not_true_eq_false, not_false_eq_true, and_self,
      ↓reduceIte] at hzero
    have hcard : (insert (bondRightSite L i) (s.erase (bondLeftSite L i))).card = s.card :=
      card_insert_erase_of_notMem_of_mem h2.2 h2.1
    simp only [closedASEPStationary_apply, hcard]
    split_ifs with hs
    · linear_combination (QAnalogue.qBinom q L N)⁻¹ * hzero
    · ring
  · rfl

/-- The $N$-particle Bethe-ansatz state `closedASEPStationary L q N` is a stationary state of the
closed ASEP generator: $M_0 \lvert S_N \rangle = 0$. -/
theorem closedASEPGenerator_closedASEPStationary (L : ℕ) (q : ℝ) (N : ℕ) :
    closedASEPGenerator L q (closedASEPStationary L q N) = 0 := by
  ext s
  rw [closedASEPGenerator_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [asepBondOp_closedASEPStationary, Pi.zero_apply]

/-! ### Boundary peeling, $q$-binomial normalization, and `IsSectorStationaryFamily` -/

/-- Left-boundary empty peeling for `asepExponent`: shifting `t : Finset (Fin L)` into
`Fin (L + 1)` via `Fin.succEmb L` (leaving site $0$ empty) preserves `asepExponent`. -/
theorem asepExponent_map_succEmb (L : ℕ) (t : Finset (Fin L)) :
    asepExponent (L + 1) (t.map (Fin.succEmb L)) = asepExponent L t := by
  rw [asepExponent_def, asepExponent_def, Finset.card_map, Finset.sum_map]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change L + 1 - 1 - (i.1 + 1) = L - 1 - i.1
  omega

private theorem zero_notMem_map_succEmb (L : ℕ) (t : Finset (Fin L)) :
    (0 : Fin (L + 1)) ∉ t.map (Fin.succEmb L) := by
  simp only [Finset.mem_map, not_exists, not_and]
  intro i _
  exact Fin.succ_ne_zero i

/-- Left-boundary occupied peeling for `asepExponent`: shifting `t : Finset (Fin L)` via
`Fin.succEmb L` and inserting site $0$ adds $L - \lvert t \rvert$ to `asepExponent`. -/
theorem asepExponent_insert_zero_map_succEmb (L : ℕ) (t : Finset (Fin L)) :
    asepExponent (L + 1) (insert (0 : Fin (L + 1)) (t.map (Fin.succEmb L))) =
      (L - t.card) + asepExponent L t := by
  have h0 : (0 : Fin (L + 1)) ∉ t.map (Fin.succEmb L) := zero_notMem_map_succEmb L t
  have hsum :
      (∑ x ∈ insert (0 : Fin (L + 1)) (t.map (Fin.succEmb L)), (L + 1 - 1 - x.1)) =
        L + ∑ i ∈ t, (L - 1 - i.1) := by
    rw [Finset.sum_insert h0, Finset.sum_map]
    change L + ∑ i ∈ t, (L + 1 - 1 - (i.1 + 1)) = L + ∑ i ∈ t, (L - 1 - i.1)
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    omega
  have hle : t.card.choose 2 ≤ ∑ i ∈ t, (L - 1 - i.1) := choose_two_le_sum_compl_val L t
  have hcard : t.card ≤ L := card_finset_le L t
  rw [asepExponent_def, asepExponent_def, hsum, Finset.card_insert_of_notMem h0,
    Finset.card_map, choose_two_succ]
  omega

/-- Right-boundary empty peeling for `asepExponent`: embedding `t : Finset (Fin L)` into
`Fin (L + 1)` via `Fin.castSuccEmb` (leaving `Fin.last L` empty) adds $\lvert t \rvert$ to
`asepExponent`. -/
theorem asepExponent_map_castSuccEmb (L : ℕ) (t : Finset (Fin L)) :
    asepExponent (L + 1) (t.map Fin.castSuccEmb) = t.card + asepExponent L t := by
  have hle : t.card.choose 2 ≤ ∑ i ∈ t, (L - 1 - i.1) := choose_two_le_sum_compl_val L t
  rw [asepExponent_def, asepExponent_def, Finset.card_map]
  simp only [Nat.add_sub_cancel]
  rw [sum_compl_val_map_castSuccEmb]; omega

/-- Right-boundary occupied peeling for `asepExponent`: embedding `t : Finset (Fin L)` into
`Fin (L + 1)` via `Fin.castSuccEmb` and inserting `Fin.last L` preserves `asepExponent`. -/
theorem asepExponent_insert_last_map_castSuccEmb (L : ℕ) (t : Finset (Fin L)) :
    asepExponent (L + 1) (insert (Fin.last L) (t.map Fin.castSuccEmb)) =
      asepExponent L t := by
  have hlast : Fin.last L ∉ t.map Fin.castSuccEmb := last_notMem_map_castSuccEmb L t
  rw [asepExponent_def, asepExponent_def, Finset.card_insert_of_notMem hlast,
    Finset.card_map, choose_two_succ]
  simp only [Nat.add_sub_cancel]
  rw [sum_compl_val_insert_last_map_castSuccEmb]; omega

private theorem map_succEmb_filter_eq_erase_zero (L : ℕ) (s : Finset (Fin (L + 1))) :
    (Finset.univ.filter (fun i : Fin L ↦ i.succ ∈ s)).map (Fin.succEmb L) = s.erase 0 := by
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
    Fin.coe_succEmb]
  induction x using Fin.cases with
  | zero =>
    simp only [ne_eq, not_true_eq_false, false_and, iff_false, not_exists, not_and]
    intro i _; exact Fin.succ_ne_zero i
  | succ i =>
    simp [Fin.succ_ne_zero]

private theorem sum_sectorFinset_succ_filter_last_notMem (L N : ℕ)
    (g : Finset (Fin (L + 1)) → ℝ) :
    (∑ s ∈ (sectorFinset (L + 1) N).filter (fun s ↦ Fin.last L ∉ s), g s) =
      ∑ t ∈ sectorFinset L N, g (t.map Fin.castSuccEmb) := by
  refine Finset.sum_nbij'
    (fun s ↦ Finset.univ.filter (fun i : Fin L ↦ i.castSucc ∈ s))
    (fun t ↦ t.map Fin.castSuccEmb) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, mem_sectorFinset] at hs ⊢
    have hmap := map_castSuccEmb_filter_eq_erase_last L s
    rw [Finset.erase_eq_of_notMem hs.2] at hmap
    have hcard := congrArg Finset.card hmap
    rw [Finset.card_map] at hcard
    exact hcard.trans hs.1
  · intro t ht
    simp only [Finset.mem_filter, mem_sectorFinset] at ht ⊢
    exact ⟨by rw [Finset.card_map, ht], last_notMem_map_castSuccEmb L t⟩
  · intro s hs
    simp only [Finset.mem_filter] at hs
    rw [map_castSuccEmb_filter_eq_erase_last, Finset.erase_eq_of_notMem hs.2]
  · intro t _; ext i; simp
  · intro s hs
    simp only [Finset.mem_filter] at hs
    congr 1
    rw [map_castSuccEmb_filter_eq_erase_last, Finset.erase_eq_of_notMem hs.2]

private theorem sum_sectorFinset_succ_filter_last_mem (L N : ℕ)
    (g : Finset (Fin (L + 1)) → ℝ) :
    (∑ s ∈ (sectorFinset (L + 1) (N + 1)).filter (fun s ↦ Fin.last L ∈ s), g s) =
      ∑ t ∈ sectorFinset L N, g (insert (Fin.last L) (t.map Fin.castSuccEmb)) := by
  refine Finset.sum_nbij'
    (fun s ↦ Finset.univ.filter (fun i : Fin L ↦ i.castSucc ∈ s))
    (fun t ↦ insert (Fin.last L) (t.map Fin.castSuccEmb)) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, mem_sectorFinset] at hs ⊢
    have hmap := map_castSuccEmb_filter_eq_erase_last L s
    have hcard := congrArg Finset.card hmap
    rw [Finset.card_map, Finset.card_erase_of_mem hs.2, hs.1, Nat.add_sub_cancel] at hcard
    exact hcard
  · intro t ht
    simp only [Finset.mem_filter, mem_sectorFinset] at ht ⊢
    refine ⟨?_, Finset.mem_insert_self _ _⟩
    rw [Finset.card_insert_of_notMem (last_notMem_map_castSuccEmb L t), Finset.card_map, ht]
  · intro s hs
    simp only [Finset.mem_filter] at hs
    rw [map_castSuccEmb_filter_eq_erase_last, Finset.insert_erase hs.2]
  · intro t _; ext i; simp [Fin.castSucc_ne_last]
  · intro s hs
    simp only [Finset.mem_filter] at hs
    congr 1
    rw [map_castSuccEmb_filter_eq_erase_last, Finset.insert_erase hs.2]

private theorem sum_sectorFinset_succ_filter_zero_notMem (L N : ℕ)
    (g : Finset (Fin (L + 1)) → ℝ) :
    (∑ s ∈ (sectorFinset (L + 1) N).filter (fun s ↦ (0 : Fin (L + 1)) ∉ s), g s) =
      ∑ t ∈ sectorFinset L N, g (t.map (Fin.succEmb L)) := by
  refine Finset.sum_nbij'
    (fun s ↦ Finset.univ.filter (fun i : Fin L ↦ i.succ ∈ s))
    (fun t ↦ t.map (Fin.succEmb L)) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, mem_sectorFinset] at hs ⊢
    have hmap := map_succEmb_filter_eq_erase_zero L s
    rw [Finset.erase_eq_of_notMem hs.2] at hmap
    have hcard := congrArg Finset.card hmap
    rw [Finset.card_map] at hcard
    exact hcard.trans hs.1
  · intro t ht
    simp only [Finset.mem_filter, mem_sectorFinset] at ht ⊢
    exact ⟨by rw [Finset.card_map, ht], zero_notMem_map_succEmb L t⟩
  · intro s hs
    simp only [Finset.mem_filter] at hs
    rw [map_succEmb_filter_eq_erase_zero, Finset.erase_eq_of_notMem hs.2]
  · intro t _; ext i; simp
  · intro s hs
    simp only [Finset.mem_filter] at hs
    congr 1
    rw [map_succEmb_filter_eq_erase_zero, Finset.erase_eq_of_notMem hs.2]

private theorem sum_sectorFinset_succ_filter_zero_mem (L N : ℕ)
    (g : Finset (Fin (L + 1)) → ℝ) :
    (∑ s ∈ (sectorFinset (L + 1) (N + 1)).filter (fun s ↦ (0 : Fin (L + 1)) ∈ s), g s) =
      ∑ t ∈ sectorFinset L N, g (insert (0 : Fin (L + 1)) (t.map (Fin.succEmb L))) := by
  refine Finset.sum_nbij'
    (fun s ↦ Finset.univ.filter (fun i : Fin L ↦ i.succ ∈ s))
    (fun t ↦ insert (0 : Fin (L + 1)) (t.map (Fin.succEmb L))) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, mem_sectorFinset] at hs ⊢
    have hmap := map_succEmb_filter_eq_erase_zero L s
    have hcard := congrArg Finset.card hmap
    rw [Finset.card_map, Finset.card_erase_of_mem hs.2, hs.1, Nat.add_sub_cancel] at hcard
    exact hcard
  · intro t ht
    simp only [Finset.mem_filter, mem_sectorFinset] at ht ⊢
    refine ⟨?_, Finset.mem_insert_self _ _⟩
    rw [Finset.card_insert_of_notMem (zero_notMem_map_succEmb L t), Finset.card_map, ht]
  · intro s hs
    simp only [Finset.mem_filter] at hs
    rw [map_succEmb_filter_eq_erase_zero, Finset.insert_erase hs.2]
  · intro t _; ext i; simp [Fin.succ_ne_zero]
  · intro s hs
    simp only [Finset.mem_filter] at hs
    congr 1
    rw [map_succEmb_filter_eq_erase_zero, Finset.insert_erase hs.2]

private theorem sum_asepUnnormWeight_succ_filter_last_notMem (L N : ℕ) (q : ℝ) :
    (∑ s ∈ (sectorFinset (L + 1) N).filter (fun s ↦ Fin.last L ∉ s),
      asepUnnormWeight (L + 1) q s) =
      q ^ N * ∑ t ∈ sectorFinset L N, asepUnnormWeight L q t := by
  rw [sum_sectorFinset_succ_filter_last_notMem, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [mem_sectorFinset] at ht
  rw [asepUnnormWeight_def, asepUnnormWeight_def, asepExponent_map_castSuccEmb, ht, pow_add]

private theorem sum_asepUnnormWeight_succ_filter_last_mem (L N : ℕ) (q : ℝ) :
    (∑ s ∈ (sectorFinset (L + 1) (N + 1)).filter (fun s ↦ Fin.last L ∈ s),
      asepUnnormWeight (L + 1) q s) =
      ∑ t ∈ sectorFinset L N, asepUnnormWeight L q t := by
  rw [sum_sectorFinset_succ_filter_last_mem]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [asepUnnormWeight_def, asepUnnormWeight_def, asepExponent_insert_last_map_castSuccEmb]

private theorem sum_asepUnnormWeight_succ_filter_zero_notMem (L N : ℕ) (q : ℝ) :
    (∑ s ∈ (sectorFinset (L + 1) N).filter (fun s ↦ (0 : Fin (L + 1)) ∉ s),
      asepUnnormWeight (L + 1) q s) =
      ∑ t ∈ sectorFinset L N, asepUnnormWeight L q t := by
  rw [sum_sectorFinset_succ_filter_zero_notMem]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [asepUnnormWeight_def, asepUnnormWeight_def, asepExponent_map_succEmb]

private theorem sum_asepUnnormWeight_succ_filter_zero_mem (L N : ℕ) (q : ℝ) :
    (∑ s ∈ (sectorFinset (L + 1) (N + 1)).filter (fun s ↦ (0 : Fin (L + 1)) ∈ s),
      asepUnnormWeight (L + 1) q s) =
      q ^ (L - N) * ∑ t ∈ sectorFinset L N, asepUnnormWeight L q t := by
  rw [sum_sectorFinset_succ_filter_zero_mem, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [mem_sectorFinset] at ht
  rw [asepUnnormWeight_def, asepUnnormWeight_def, asepExponent_insert_zero_map_succEmb, ht,
    pow_add]

/-- The sum of the unnormalized Bethe-ansatz weights $q^{\sum_{j=1}^N (L - j + 1 - n_j)}$ over all
$N$-particle configurations on $L$ sites equals the Gaussian $q$-binomial coefficient
$\genfrac{[}{]}{0pt}{}{L}{N}_q$. -/
theorem sum_asepUnnormWeight_eq_qBinom (L N : ℕ) (q : ℝ) :
    ∑ s ∈ sectorFinset L N, asepUnnormWeight L q s = QAnalogue.qBinom q L N := by
  induction L generalizing N with
  | zero =>
    cases N with
    | zero => simp [asepUnnormWeight_def, asepExponent_def]
    | succ N =>
      have hempty : sectorFinset 0 (N + 1) = ∅ := by
        ext s
        simp only [mem_sectorFinset, Finset.notMem_empty, iff_false]
        have hle := card_finset_le 0 s; omega
      simp [hempty]
  | succ L ih =>
    cases N with
    | zero => simp [asepUnnormWeight_def, asepExponent_def]
    | succ N =>
      rw [← Finset.sum_filter_add_sum_filter_not (sectorFinset (L + 1) (N + 1))
        (fun s ↦ Fin.last L ∈ s),
        sum_asepUnnormWeight_succ_filter_last_mem,
        sum_asepUnnormWeight_succ_filter_last_notMem, ih N, ih (N + 1),
        QAnalogue.qBinom_succ_succ, add_comm]

/-- For $0 \le q$ and $N \le L$, the Gaussian $q$-binomial coefficient
$\genfrac{[}{]}{0pt}{}{L}{N}_q$ is strictly positive. -/
theorem qBinom_pos_of_nonneg {q : ℝ} (hq : 0 ≤ q) {L N : ℕ} (hN : N ≤ L) :
    0 < QAnalogue.qBinom q L N := by
  have hmul := QAnalogue.qBinom_mul_qFactorial q hN
  have hL : 0 < QAnalogue.qFactorial q L := QCalculus.qFactorial_pos hq L
  have hden : 0 ≤ QAnalogue.qFactorial q N * QAnalogue.qFactorial q (L - N) :=
    mul_nonneg (QCalculus.qFactorial_pos hq N).le (QCalculus.qFactorial_pos hq (L - N)).le
  exact pos_of_mul_pos_left (hmul.symm ▸ hL) hden

/-- The $N$-particle Bethe-ansatz stationary state `closedASEPStationary L q N` lies in the
$N$-particle subspace $W_N$. -/
theorem closedASEPStationary_mem_sectorSubmodule (L : ℕ) (q : ℝ) (N : ℕ) :
    closedASEPStationary L q N ∈ sectorSubmodule L N := by
  rw [mem_sectorSubmodule_iff]; intro s hs; simp [hs]

/-- Whenever $\genfrac{[}{]}{0pt}{}{L}{N}_q \ne 0$, the $N$-particle Bethe-ansatz stationary state
is normalized to $\langle L_N \vert S_N \rangle = 1$. -/
theorem stateInner_leftSectorVec_closedASEPStationary {L N : ℕ} {q : ℝ}
    (hq : QAnalogue.qBinom q L N ≠ 0) :
    stateInner (leftSectorVec L N) (closedASEPStationary L q N) = 1 := by
  rw [stateInner_leftSectorVec]
  have hrew :
      (∑ s ∈ sectorFinset L N, closedASEPStationary L q N s) =
      (QAnalogue.qBinom q L N)⁻¹ * ∑ s ∈ sectorFinset L N, asepUnnormWeight L q s := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [mem_sectorFinset] at hs; simp [hs]
  rw [hrew, sum_asepUnnormWeight_eq_qBinom, inv_mul_cancel₀ hq]

/-- The Bethe-ansatz states `closedASEPStationary L q` form a normalized sector-stationary family
for `closedASEPGenerator L q` whenever $\genfrac{[}{]}{0pt}{}{L}{N}_q \ne 0$ for all $N \le L$. -/
theorem closedASEPStationary_isSectorStationaryFamily {L : ℕ} {q : ℝ}
    (hq : ∀ N ≤ L, QAnalogue.qBinom q L N ≠ 0) :
    IsSectorStationaryFamily L (closedASEPGenerator L q) (closedASEPStationary L q) where
  mem_sector N _ := closedASEPStationary_mem_sectorSubmodule L q N
  stationary N _ := closedASEPGenerator_closedASEPStationary L q N
  normalized N hN := stateInner_leftSectorVec_closedASEPStationary (hq N hN)

/-- For $0 \le q$, the Bethe-ansatz states `closedASEPStationary L q` unconditionally form a
normalized sector-stationary family for `closedASEPGenerator L q`. -/
theorem closedASEPStationary_isSectorStationaryFamily_of_nonneg {L : ℕ} {q : ℝ} (hq : 0 ≤ q) :
    IsSectorStationaryFamily L (closedASEPGenerator L q) (closedASEPStationary L q) :=
  closedASEPStationary_isSectorStationaryFamily fun _ hN ↦ (qBinom_pos_of_nonneg hq hN).ne'

/-- Specialization of homogeneous Langmuir kinetics sector weights to the closed ASEP:
$p_N = \binom{L}{N} \alpha^N$ for $N \le L$. -/
theorem closedASEP_sectorWeight_homogeneous {L : ℕ} {q : ℝ}
    (hq : ∀ N ≤ L, QAnalogue.qBinom q L N ≠ 0) (α : ℝ) {N : ℕ} (hN : N ≤ L) :
    sectorWeight L (closedASEPStationary L q) (fun _ ↦ α) (fun _ ↦ (1 : ℝ)) N =
      (L.choose N : ℝ) * α ^ N :=
  sectorWeight_homogeneous (closedASEPStationary_isSectorStationaryFamily hq) α hN

/-- Sato--Nishinari conjecture for the closed ASEP with infinitesimal homogeneous Langmuir kinetics:
the leading-order stationary state is
$\lvert S \rangle = \frac{1}{(1 + \alpha)^L} \sum_{N=0}^L \binom{L}{N} \alpha^N
\lvert S_N \rangle$. -/
theorem closedASEP_leadingStationaryState_homogeneous {L : ℕ} {q : ℝ}
    (hq : ∀ N ≤ L, QAnalogue.qBinom q L N ≠ 0) (α : ℝ) :
    leadingStationaryState L (closedASEPStationary L q) (fun _ ↦ α) (fun _ ↦ (1 : ℝ)) =
      ((1 + α) ^ L)⁻¹ •
        ∑ N ∈ Finset.range (L + 1),
          ((L.choose N : ℝ) * α ^ N) • closedASEPStationary L q N :=
  leadingStationaryState_homogeneous (closedASEPStationary_isSectorStationaryFamily hq) α

/-- Sato--Nishinari formula for the closed ASEP with homogeneous Langmuir kinetics under $0 \le q$.
-/
theorem closedASEP_leadingStationaryState_homogeneous_of_nonneg {L : ℕ} {q : ℝ}
    (hq : 0 ≤ q) (α : ℝ) :
    leadingStationaryState L (closedASEPStationary L q) (fun _ ↦ α) (fun _ ↦ (1 : ℝ)) =
      ((1 + α) ^ L)⁻¹ •
        ∑ N ∈ Finset.range (L + 1),
          ((L.choose N : ℝ) * α ^ N) • closedASEPStationary L q N :=
  closedASEP_leadingStationaryState_homogeneous
    (fun _ hN ↦ (qBinom_pos_of_nonneg hq hN).ne') α

/-! ### Boundary site occupations and four-sector boundary decomposition -/

/-- Sum of unnormalized Bethe-ansatz weights over $N$-particle configurations with site $0$
occupied ($1 \le L$, $1 \le N$):
$\sum_{s \ni 0} q^{\mathrm{asepExponent}\,L\,s} = q^{L - N}
\genfrac{[}{]}{0pt}{}{L - 1}{N - 1}_q$. -/
theorem sum_asepUnnormWeight_filter_zero_mem {L N : ℕ} (hL : 1 ≤ L) (hN : 1 ≤ N) (q : ℝ) :
    (∑ s ∈ (sectorFinset L N).filter (fun s ↦ (⟨0, by omega⟩ : Fin L) ∈ s),
      asepUnnormWeight L q s) =
      q ^ (L - N) * QAnalogue.qBinom q (L - 1) (N - 1) := by
  obtain ⟨L', rfl⟩ := Nat.exists_eq_add_of_le' hL
  obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_le' hN
  simp only [Nat.add_sub_cancel, Nat.add_sub_add_right]
  have h0 : (⟨0, by omega⟩ : Fin (L' + 1)) = 0 := rfl
  rw [h0, sum_asepUnnormWeight_succ_filter_zero_mem, sum_asepUnnormWeight_eq_qBinom]

/-- Sum of unnormalized Bethe-ansatz weights over $N$-particle configurations with site $L - 1$
occupied ($1 \le L$, $1 \le N$):
$\sum_{s \ni L - 1} q^{\mathrm{asepExponent}\,L\,s} =
\genfrac{[}{]}{0pt}{}{L - 1}{N - 1}_q$. -/
theorem sum_asepUnnormWeight_filter_last_mem {L N : ℕ} (hL : 1 ≤ L) (hN : 1 ≤ N) (q : ℝ) :
    (∑ s ∈ (sectorFinset L N).filter (fun s ↦ (⟨L - 1, by omega⟩ : Fin L) ∈ s),
      asepUnnormWeight L q s) =
      QAnalogue.qBinom q (L - 1) (N - 1) := by
  obtain ⟨L', rfl⟩ := Nat.exists_eq_add_of_le' hL
  obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_le' hN
  simp only [Nat.add_sub_cancel]
  have hlast : (⟨L', by omega⟩ : Fin (L' + 1)) = Fin.last L' := rfl
  rw [hlast, sum_asepUnnormWeight_succ_filter_last_mem, sum_asepUnnormWeight_eq_qBinom]

/-- Denominator-cleared $q$-binomial absorption identity
$\genfrac{[}{]}{0pt}{}{L}{N}_q (1 - q^N) = (1 - q^L)
\genfrac{[}{]}{0pt}{}{L - 1}{N - 1}_q$ for $1 \le L$ and $1 \le N$. -/
theorem qBinom_mul_one_sub_pow {L N : ℕ} (hL : 1 ≤ L) (hN : 1 ≤ N) (q : ℝ) :
    QAnalogue.qBinom q L N * (1 - q ^ N) =
      (1 - q ^ L) * QAnalogue.qBinom q (L - 1) (N - 1) := by
  obtain ⟨L', rfl⟩ := Nat.exists_eq_add_of_le' hL
  obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_le' hN
  simp only [Nat.add_sub_cancel]
  have habs := QAnalogue.qBinom_succ_mul_qInt q L' N'
  rw [← QAnalogue.one_sub_mul_qInt q (N' + 1), ← QAnalogue.one_sub_mul_qInt q (L' + 1)]
  calc
    QAnalogue.qBinom q (L' + 1) (N' + 1) * ((1 - q) * QAnalogue.qInt q (N' + 1))
      = (1 - q) * (QAnalogue.qBinom q (L' + 1) (N' + 1) * QAnalogue.qInt q (N' + 1)) := by ring
    _ = (1 - q) * (QAnalogue.qInt q (L' + 1) * QAnalogue.qBinom q L' N') := by rw [habs]
    _ = (1 - q) * QAnalogue.qInt q (L' + 1) * QAnalogue.qBinom q L' N' := by ring

/-- $q$-binomial ratio identity
$\frac{\genfrac{[}{]}{0pt}{}{L - 1}{N - 1}_q}{\genfrac{[}{]}{0pt}{}{L}{N}_q} =
\frac{1 - q^N}{1 - q^L}$ for $1 \le L$, $1 \le N$,
$\genfrac{[}{]}{0pt}{}{L}{N}_q \ne 0$, and $1 - q^L \ne 0$. -/
theorem qBinom_pred_div_qBinom {L N : ℕ} (hL : 1 ≤ L) (hN : 1 ≤ N) {q : ℝ}
    (hqB : QAnalogue.qBinom q L N ≠ 0) (hqL : 1 - q ^ L ≠ 0) :
    QAnalogue.qBinom q (L - 1) (N - 1) / QAnalogue.qBinom q L N =
      (1 - q ^ N) / (1 - q ^ L) := by
  rw [div_eq_div_iff hqB hqL]
  linear_combination -(qBinom_mul_one_sub_pow hL hN q)

/-- Single-site particle occupation expectation in `closedASEPStationary L q N` expressed as a
filtered sector sum of `asepUnnormWeight`. -/
theorem siteOccupation_closedASEPStationary (L : ℕ) (q : ℝ) (N : ℕ) (i : Fin L) :
    siteOccupation i (closedASEPStationary L q N) =
      (QAnalogue.qBinom q L N)⁻¹ *
        ∑ s ∈ (sectorFinset L N).filter (fun s ↦ i ∈ s), asepUnnormWeight L q s := by
  rw [siteOccupation_def, sectorFinset_def, Finset.mul_sum]
  simp only [closedASEPStationary_apply]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext s; simp [and_comm]

/-- Left-boundary occupation density in the $N$-particle closed ASEP stationary state:
$\langle \tau_1 \rangle_N = q^{L - N} \frac{1 - q^N}{1 - q^L}$. -/
theorem siteOccupation_zero_closedASEPStationary {L N : ℕ} (hL : 1 ≤ L) {q : ℝ}
    (hqB : QAnalogue.qBinom q L N ≠ 0) (hqL : 1 - q ^ L ≠ 0) :
    siteOccupation ⟨0, by omega⟩ (closedASEPStationary L q N) =
      q ^ (L - N) * ((1 - q ^ N) / (1 - q ^ L)) := by
  rw [siteOccupation_closedASEPStationary]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [sectorFinset_zero, Finset.filter_singleton]
  · rw [sum_asepUnnormWeight_filter_zero_mem hL hN,
      show (QAnalogue.qBinom q L N)⁻¹ * (q ^ (L - N) * QAnalogue.qBinom q (L - 1) (N - 1)) =
        q ^ (L - N) * (QAnalogue.qBinom q (L - 1) (N - 1) / QAnalogue.qBinom q L N) by
        rw [div_eq_mul_inv]; ring,
      qBinom_pred_div_qBinom hL hN hqB hqL]

/-- Right-boundary occupation density in the $N$-particle closed ASEP stationary state:
$\langle \tau_L \rangle_N = \frac{1 - q^N}{1 - q^L}$. -/
theorem siteOccupation_last_closedASEPStationary {L N : ℕ} (hL : 1 ≤ L) {q : ℝ}
    (hqB : QAnalogue.qBinom q L N ≠ 0) (hqL : 1 - q ^ L ≠ 0) :
    siteOccupation ⟨L - 1, by omega⟩ (closedASEPStationary L q N) =
      (1 - q ^ N) / (1 - q ^ L) := by
  rw [siteOccupation_closedASEPStationary]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [sectorFinset_zero, Finset.filter_singleton]
  · rw [sum_asepUnnormWeight_filter_last_mem hL hN, ← div_eq_inv_mul,
      qBinom_pred_div_qBinom hL hN hqB hqL]

/-- Partial $N$-particle sector rate $A_N^{\tau_1, \tau_L}$ restricted to configurations with
prescribed boundary occupations $\tau_1, \tau_L \in \mathrm{Bool}$ at sites $0$ and $L - 1$. -/
def boundarySectorRate (L : ℕ) (hL : 1 ≤ L) (S : ℕ → StateSpace L) (α : Fin L → ℝ)
    (N : ℕ) (τ₁ τ₂ : Bool) : ℝ :=
  ∑ s ∈ (sectorFinset L N).filter (fun s ↦
    decide ((⟨0, by omega⟩ : Fin L) ∈ s) = τ₁ ∧
      decide ((⟨L - 1, by omega⟩ : Fin L) ∈ s) = τ₂),
    S N s * ∑ i ∈ s, α i

theorem boundarySectorRate_def (L : ℕ) (hL : 1 ≤ L) (S : ℕ → StateSpace L) (α : Fin L → ℝ)
    (N : ℕ) (τ₁ τ₂ : Bool) :
    boundarySectorRate L hL S α N τ₁ τ₂ =
      ∑ s ∈ (sectorFinset L N).filter (fun s ↦
        decide ((⟨0, by omega⟩ : Fin L) ∈ s) = τ₁ ∧
          decide ((⟨L - 1, by omega⟩ : Fin L) ∈ s) = τ₂),
        S N s * ∑ i ∈ s, α i := rfl

/-- Four-sector boundary decomposition of the $N$-particle sector rate:
$A_N = A_N^{0,0} + A_N^{0,1} + A_N^{1,0} + A_N^{1,1}$. -/
theorem sectorAdsorptionRate_eq_sum_boundarySectorRate {L : ℕ} (hL : 1 ≤ L)
    (S : ℕ → StateSpace L) (α : Fin L → ℝ) (N : ℕ) :
    sectorAdsorptionRate L S α N =
      boundarySectorRate L hL S α N false false +
        boundarySectorRate L hL S α N false true +
        boundarySectorRate L hL S α N true false +
        boundarySectorRate L hL S α N true true := by
  rw [sectorAdsorptionRate_def]
  simp only [boundarySectorRate_def, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  cases decide ((⟨0, by omega⟩ : Fin L) ∈ s) <;>
    cases decide ((⟨L - 1, by omega⟩ : Fin L) ∈ s) <;> simp

/-- Explicit filter-sum form of the four-sector boundary decomposition of
`sectorAdsorptionRate L S α N`. -/
theorem sectorAdsorptionRate_four_sector_split {L : ℕ} (hL : 1 ≤ L)
    (S : ℕ → StateSpace L) (α : Fin L → ℝ) (N : ℕ) :
    sectorAdsorptionRate L S α N =
      (∑ s ∈ (sectorFinset L N).filter (fun s ↦
          (⟨0, by omega⟩ : Fin L) ∉ s ∧ (⟨L - 1, by omega⟩ : Fin L) ∉ s),
        S N s * ∑ i ∈ s, α i) +
      (∑ s ∈ (sectorFinset L N).filter (fun s ↦
          (⟨0, by omega⟩ : Fin L) ∉ s ∧ (⟨L - 1, by omega⟩ : Fin L) ∈ s),
        S N s * ∑ i ∈ s, α i) +
      (∑ s ∈ (sectorFinset L N).filter (fun s ↦
          (⟨0, by omega⟩ : Fin L) ∈ s ∧ (⟨L - 1, by omega⟩ : Fin L) ∉ s),
        S N s * ∑ i ∈ s, α i) +
      (∑ s ∈ (sectorFinset L N).filter (fun s ↦
          (⟨0, by omega⟩ : Fin L) ∈ s ∧ (⟨L - 1, by omega⟩ : Fin L) ∈ s),
        S N s * ∑ i ∈ s, α i) := by
  rw [sectorAdsorptionRate_eq_sum_boundarySectorRate hL S α N]
  simp [boundarySectorRate_def]

/-! ### General-$q$ Open ASEP(-LK) sector rates $A_N, B_N$, weights $p_N$, and ${}_2\phi_0$ sum -/

/-- Pointwise decomposition of `openASEPLKAlpha L α a δ` on a chain of length $L \ge 2$ into bulk
rate $a$ plus boundary shifts at sites $0$ and $L - 1$. -/
theorem openASEPLKAlpha_eq_add_ite {L : ℕ} (hL : 2 ≤ L) (α a δ : ℝ) (i : Fin L) :
    openASEPLKAlpha L α a δ i =
      a + (if i = ⟨0, by omega⟩ then α - a else 0) +
        (if i = ⟨L - 1, by omega⟩ then δ - a else 0) := by
  rw [openASEPLKAlpha_apply]
  have h0_iff : i = ⟨0, by omega⟩ ↔ i.1 = 0 := ⟨congrArg Fin.val, fun h ↦ Fin.ext h⟩
  have hlast_iff : i = ⟨L - 1, by omega⟩ ↔ i.1 + 1 = L :=
    ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega,
     fun h ↦ by ext; dsimp; omega⟩
  simp only [h0_iff, hlast_iff]
  split_ifs <;> first | omega | ring

/-- For $L \ge 2$ and any $N$-particle configuration `s ∈ sectorFinset L N`, the sum of
`openASEPLKAlpha L α a δ` over `s` equals $a N$ plus boundary adjustments at sites $0$ and
$L - 1$. -/
theorem sum_openASEPLKAlpha {L : ℕ} (hL : 2 ≤ L) (α a δ : ℝ) {N : ℕ} {s : Finset (Fin L)}
    (hs : s ∈ sectorFinset L N) :
    ∑ i ∈ s, openASEPLKAlpha L α a δ i =
      a * (N : ℝ) +
        (if (⟨0, by omega⟩ : Fin L) ∈ s then α - a else 0) +
        (if (⟨L - 1, by omega⟩ : Fin L) ∈ s then δ - a else 0) := by
  rw [mem_sectorFinset] at hs
  simp_rw [openASEPLKAlpha_eq_add_ite hL α a δ]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 : (∑ _i ∈ s, a) = a * (N : ℝ) := by simp [hs, nsmul_eq_mul, mul_comm]
  have h2 :
      (∑ i ∈ s, if i = (⟨0, by omega⟩ : Fin L) then α - a else 0) =
        if (⟨0, by omega⟩ : Fin L) ∈ s then α - a else 0 := by simp
  have h3 :
      (∑ i ∈ s, if i = (⟨L - 1, by omega⟩ : Fin L) then δ - a else 0) =
        if (⟨L - 1, by omega⟩ : Fin L) ∈ s then δ - a else 0 := by simp
  rw [h1, h2, h3]

/-- For $L \ge 2$ and any $N$-particle configuration `s ∈ sectorFinset L N`, the sum of
`openASEPLKBeta L γ b β` over `s` equals $b N$ plus boundary adjustments at sites $0$ and
$L - 1$. -/
theorem sum_openASEPLKBeta {L : ℕ} (hL : 2 ≤ L) (γ b β : ℝ) {N : ℕ} {s : Finset (Fin L)}
    (hs : s ∈ sectorFinset L N) :
    ∑ i ∈ s, openASEPLKBeta L γ b β i =
      b * (N : ℝ) +
        (if (⟨0, by omega⟩ : Fin L) ∈ s then γ - b else 0) +
        (if (⟨L - 1, by omega⟩ : Fin L) ∈ s then β - b else 0) :=
  sum_openASEPLKAlpha hL γ b β hs

private theorem zero_mem_map_castSuccEmb (L : ℕ) (t : Finset (Fin (L + 1))) :
    (0 : Fin (L + 2)) ∈ t.map Fin.castSuccEmb ↔ (0 : Fin (L + 1)) ∈ t :=
  Finset.mem_map' Fin.castSuccEmb (a := (0 : Fin (L + 1)))

private theorem zero_mem_insert_last_map_castSuccEmb (L : ℕ) (t : Finset (Fin (L + 1))) :
    (0 : Fin (L + 2)) ∈ insert (Fin.last (L + 1)) (t.map Fin.castSuccEmb) ↔
      (0 : Fin (L + 1)) ∈ t := by
  rw [Finset.mem_insert, zero_mem_map_castSuccEmb]
  exact or_iff_right (Fin.castSucc_ne_last (0 : Fin (L + 1)))

private theorem sum_asepUnnormWeight_two_boundary_notMem_notMem (L' N : ℕ) (q : ℝ) :
    (∑ s ∈ (sectorFinset (L' + 2) N).filter (fun s ↦
      (0 : Fin (L' + 2)) ∉ s ∧ Fin.last (L' + 1) ∉ s), asepUnnormWeight (L' + 2) q s) =
      q ^ N * QAnalogue.qBinom q L' N := by
  have hrew : (sectorFinset (L' + 2) N).filter (fun s ↦
      (0 : Fin (L' + 2)) ∉ s ∧ Fin.last (L' + 1) ∉ s) =
      ((sectorFinset (L' + 2) N).filter (fun s ↦ Fin.last (L' + 1) ∉ s)).filter
        (fun s ↦ (0 : Fin (L' + 2)) ∉ s) := by ext s; simp only [Finset.mem_filter]; tauto
  rw [hrew, Finset.sum_filter, sum_sectorFinset_succ_filter_last_notMem (L' + 1) N
    (fun s ↦ if (0 : Fin (L' + 2)) ∉ s then asepUnnormWeight (L' + 2) q s else 0)]
  have hinner :
      (∑ t ∈ sectorFinset (L' + 1) N,
        if (0 : Fin (L' + 2)) ∉ t.map Fin.castSuccEmb then
          asepUnnormWeight (L' + 2) q (t.map Fin.castSuccEmb) else 0) =
      q ^ N * ∑ t ∈ (sectorFinset (L' + 1) N).filter (fun t ↦ (0 : Fin (L' + 1)) ∉ t),
        asepUnnormWeight (L' + 1) q t := by
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [mem_sectorFinset] at ht
    simp only [zero_mem_map_castSuccEmb, asepUnnormWeight_def, asepExponent_map_castSuccEmb,
      ht, pow_add]; split_ifs <;> ring
  rw [hinner, sum_asepUnnormWeight_succ_filter_zero_notMem, sum_asepUnnormWeight_eq_qBinom]

private theorem sum_asepUnnormWeight_two_boundary_notMem_mem (L' N' : ℕ) (q : ℝ) :
    (∑ s ∈ (sectorFinset (L' + 2) (N' + 1)).filter (fun s ↦
      (0 : Fin (L' + 2)) ∉ s ∧ Fin.last (L' + 1) ∈ s), asepUnnormWeight (L' + 2) q s) =
      QAnalogue.qBinom q L' N' := by
  have hrew : (sectorFinset (L' + 2) (N' + 1)).filter (fun s ↦
      (0 : Fin (L' + 2)) ∉ s ∧ Fin.last (L' + 1) ∈ s) =
      ((sectorFinset (L' + 2) (N' + 1)).filter (fun s ↦ Fin.last (L' + 1) ∈ s)).filter
        (fun s ↦ (0 : Fin (L' + 2)) ∉ s) := by ext s; simp only [Finset.mem_filter]; tauto
  rw [hrew, Finset.sum_filter, sum_sectorFinset_succ_filter_last_mem (L' + 1) N'
    (fun s ↦ if (0 : Fin (L' + 2)) ∉ s then asepUnnormWeight (L' + 2) q s else 0)]
  have hinner :
      (∑ t ∈ sectorFinset (L' + 1) N',
        if (0 : Fin (L' + 2)) ∉ insert (Fin.last (L' + 1)) (t.map Fin.castSuccEmb) then
          asepUnnormWeight (L' + 2) q (insert (Fin.last (L' + 1)) (t.map Fin.castSuccEmb)) else 0) =
      ∑ t ∈ (sectorFinset (L' + 1) N').filter (fun t ↦ (0 : Fin (L' + 1)) ∉ t),
        asepUnnormWeight (L' + 1) q t := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [zero_mem_insert_last_map_castSuccEmb, asepUnnormWeight_def,
      asepExponent_insert_last_map_castSuccEmb]
  rw [hinner, sum_asepUnnormWeight_succ_filter_zero_notMem, sum_asepUnnormWeight_eq_qBinom]

private theorem sum_asepUnnormWeight_two_boundary_mem_notMem (L' N' : ℕ) (q : ℝ) :
    (∑ s ∈ (sectorFinset (L' + 2) (N' + 1)).filter (fun s ↦
      (0 : Fin (L' + 2)) ∈ s ∧ Fin.last (L' + 1) ∉ s), asepUnnormWeight (L' + 2) q s) =
      q ^ (L' + 1) * QAnalogue.qBinom q L' N' := by
  have hrew : (sectorFinset (L' + 2) (N' + 1)).filter (fun s ↦
      (0 : Fin (L' + 2)) ∈ s ∧ Fin.last (L' + 1) ∉ s) =
      ((sectorFinset (L' + 2) (N' + 1)).filter (fun s ↦ Fin.last (L' + 1) ∉ s)).filter
        (fun s ↦ (0 : Fin (L' + 2)) ∈ s) := by ext s; simp only [Finset.mem_filter]; tauto
  rw [hrew, Finset.sum_filter, sum_sectorFinset_succ_filter_last_notMem (L' + 1) (N' + 1)
    (fun s ↦ if (0 : Fin (L' + 2)) ∈ s then asepUnnormWeight (L' + 2) q s else 0)]
  have hinner :
      (∑ t ∈ sectorFinset (L' + 1) (N' + 1),
        if (0 : Fin (L' + 2)) ∈ t.map Fin.castSuccEmb then
          asepUnnormWeight (L' + 2) q (t.map Fin.castSuccEmb) else 0) =
      q ^ (N' + 1) * ∑ t ∈ (sectorFinset (L' + 1) (N' + 1)).filter (fun t ↦ (0 : Fin (L' + 1)) ∈ t),
        asepUnnormWeight (L' + 1) q t := by
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [mem_sectorFinset] at ht
    simp only [zero_mem_map_castSuccEmb, asepUnnormWeight_def, asepExponent_map_castSuccEmb,
      ht, pow_add]; split_ifs <;> ring
  rw [hinner, sum_asepUnnormWeight_succ_filter_zero_mem, sum_asepUnnormWeight_eq_qBinom]
  by_cases hN'L : N' ≤ L'
  · rw [← mul_assoc, ← pow_add, show N' + 1 + (L' - N') = L' + 1 by omega]
  · rw [QAnalogue.qBinom_eq_zero_of_lt q (by omega : L' < N')]; ring

private theorem sum_asepUnnormWeight_two_boundary_mem_mem (L' N' : ℕ) (q : ℝ) :
    (∑ s ∈ (sectorFinset (L' + 2) (N' + 2)).filter (fun s ↦
      (0 : Fin (L' + 2)) ∈ s ∧ Fin.last (L' + 1) ∈ s), asepUnnormWeight (L' + 2) q s) =
      q ^ (L' - N') * QAnalogue.qBinom q L' N' := by
  have hrew : (sectorFinset (L' + 2) (N' + 2)).filter (fun s ↦
      (0 : Fin (L' + 2)) ∈ s ∧ Fin.last (L' + 1) ∈ s) =
      ((sectorFinset (L' + 2) (N' + 2)).filter (fun s ↦ Fin.last (L' + 1) ∈ s)).filter
        (fun s ↦ (0 : Fin (L' + 2)) ∈ s) := by ext s; simp only [Finset.mem_filter]; tauto
  rw [hrew, Finset.sum_filter, sum_sectorFinset_succ_filter_last_mem (L' + 1) (N' + 1)
    (fun s ↦ if (0 : Fin (L' + 2)) ∈ s then asepUnnormWeight (L' + 2) q s else 0)]
  have hinner :
      (∑ t ∈ sectorFinset (L' + 1) (N' + 1),
        if (0 : Fin (L' + 2)) ∈ insert (Fin.last (L' + 1)) (t.map Fin.castSuccEmb) then
          asepUnnormWeight (L' + 2) q (insert (Fin.last (L' + 1)) (t.map Fin.castSuccEmb)) else 0) =
      ∑ t ∈ (sectorFinset (L' + 1) (N' + 1)).filter (fun t ↦ (0 : Fin (L' + 1)) ∈ t),
        asepUnnormWeight (L' + 1) q t := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [zero_mem_insert_last_map_castSuccEmb, asepUnnormWeight_def,
      asepExponent_insert_last_map_castSuccEmb]
  rw [hinner, sum_asepUnnormWeight_succ_filter_zero_mem, sum_asepUnnormWeight_eq_qBinom]

private theorem boundarySectorRate_closedASEP_openASEPLKAlpha_aux (L' N : ℕ)
    (q α a δ : ℝ) (τ₁ τ₂ : Bool) :
    boundarySectorRate (L' + 2) (by omega) (closedASEPStationary (L' + 2) q)
        (openASEPLKAlpha (L' + 2) α a δ) N τ₁ τ₂ =
      (QAnalogue.qBinom q (L' + 2) N)⁻¹ *
        (a * (N : ℝ) + (if τ₁ = true then α - a else 0) +
          (if τ₂ = true then δ - a else 0)) *
        ∑ s ∈ (sectorFinset (L' + 2) N).filter (fun s ↦
          decide ((0 : Fin (L' + 2)) ∈ s) = τ₁ ∧
            decide (Fin.last (L' + 1) ∈ s) = τ₂),
          asepUnnormWeight (L' + 2) q s := by
  have h0_eq : (⟨0, by omega⟩ : Fin (L' + 2)) = 0 := rfl
  have hlast_eq : (⟨L' + 2 - 1, by omega⟩ : Fin (L' + 2)) = Fin.last (L' + 1) := rfl
  rw [boundarySectorRate_def, Finset.mul_sum]
  refine Finset.sum_congr (by rw [h0_eq, hlast_eq]) fun s hs ↦ ?_
  rw [Finset.mem_filter] at hs
  rw [sum_openASEPLKAlpha (by omega : 2 ≤ L' + 2) α a δ hs.1]
  have hsN : s.card = N := mem_sectorFinset.mp hs.1
  simp only [closedASEPStationary_apply, hsN, ↓reduceIte, h0_eq, hlast_eq]
  have hτ₁ :
      (if (0 : Fin (L' + 2)) ∈ s then α - a else 0) =
        if τ₁ = true then α - a else 0 := by
    rw [← hs.2.1]; by_cases h : (0 : Fin (L' + 2)) ∈ s <;> simp [h]
  have hτ₂ :
      (if Fin.last (L' + 1) ∈ s then δ - a else 0) =
        if τ₂ = true then δ - a else 0 := by
    rw [← hs.2.2]; by_cases h : Fin.last (L' + 1) ∈ s <;> simp [h]
  rw [hτ₁, hτ₂]
  ring

/-- Explicit four-sector formulas $A_N^{0,0}, A_N^{0,1}, A_N^{1,0}, A_N^{1,1}$ for the partial
sector adsorption rates of `openASEPLKAlpha L α a δ` in `closedASEPStationary L q N` ($2 \le L$).
-/
theorem boundarySectorRate_closedASEP_openASEPLKAlpha {L : ℕ} (hL : 2 ≤ L)
    (q α a δ : ℝ) (N : ℕ) :
    boundarySectorRate L (by omega) (closedASEPStationary L q)
        (openASEPLKAlpha L α a δ) N false false =
      (QAnalogue.qBinom q (L - 2) N / QAnalogue.qBinom q L N) * q ^ N * (a * (N : ℝ)) ∧
    (1 ≤ N →
      boundarySectorRate L (by omega) (closedASEPStationary L q)
          (openASEPLKAlpha L α a δ) N false true =
        (QAnalogue.qBinom q (L - 2) (N - 1) / QAnalogue.qBinom q L N) *
          (a * ((N : ℝ) - 1) + δ)) ∧
    (1 ≤ N →
      boundarySectorRate L (by omega) (closedASEPStationary L q)
          (openASEPLKAlpha L α a δ) N true false =
        (QAnalogue.qBinom q (L - 2) (N - 1) / QAnalogue.qBinom q L N) *
          q ^ (L - 1) * (α + a * ((N : ℝ) - 1))) ∧
    (2 ≤ N →
      boundarySectorRate L (by omega) (closedASEPStationary L q)
          (openASEPLKAlpha L α a δ) N true true =
        (QAnalogue.qBinom q (L - 2) (N - 2) / QAnalogue.qBinom q L N) *
          q ^ (L - N) * (α + a * ((N : ℝ) - 2) + δ)) := by
  obtain ⟨L', rfl⟩ := Nat.exists_eq_add_of_le' hL
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [boundarySectorRate_closedASEP_openASEPLKAlpha_aux]
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not,
      sum_asepUnnormWeight_two_boundary_notMem_notMem, Nat.add_sub_cancel, div_eq_mul_inv]; ring
  · intro hN; obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_le' hN
    rw [boundarySectorRate_closedASEP_openASEPLKAlpha_aux]
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, decide_eq_true_eq,
      sum_asepUnnormWeight_two_boundary_notMem_mem, Nat.add_sub_cancel, div_eq_mul_inv]; ring
  · intro hN; obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_le' hN
    rw [boundarySectorRate_closedASEP_openASEPLKAlpha_aux]
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, decide_eq_true_eq,
      sum_asepUnnormWeight_two_boundary_mem_notMem, Nat.add_sub_cancel,
      show L' + 2 - 1 = L' + 1 by omega, div_eq_mul_inv]; ring
  · intro hN2; obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_le' hN2
    rw [boundarySectorRate_closedASEP_openASEPLKAlpha_aux]
    simp only [↓reduceIte, decide_eq_true_eq, sum_asepUnnormWeight_two_boundary_mem_mem,
      Nat.add_sub_cancel, Nat.add_sub_add_right, div_eq_mul_inv]; ring

/-- For any normalized $N$-particle state $\lvert S_N \rangle \in W_N$ on $L \ge 2$ sites, the
sector adsorption rate for `openASEPLKAlpha L α a δ` decomposes linearly into the bulk term $a N$
and boundary occupation expectations at sites $0$ and $L - 1$. -/
theorem sectorAdsorptionRate_openASEPLKAlpha_eq_add_siteOccupation {L : ℕ} (hL : 2 ≤ L)
    {S : ℕ → StateSpace L} {N : ℕ} (hmem : S N ∈ sectorSubmodule L N)
    (hnorm : stateInner (leftSectorVec L N) (S N) = 1) (α a δ : ℝ) :
    sectorAdsorptionRate L S (openASEPLKAlpha L α a δ) N =
      a * (N : ℝ) + (α - a) * siteOccupation ⟨0, by omega⟩ (S N) +
        (δ - a) * siteOccupation ⟨L - 1, by omega⟩ (S N) := by
  rw [sectorAdsorptionRate_def]
  have hsum :
      (∑ s ∈ sectorFinset L N, S N s * ∑ i ∈ s, openASEPLKAlpha L α a δ i) =
      (∑ s ∈ sectorFinset L N, S N s * (a * (N : ℝ))) +
        (∑ s ∈ sectorFinset L N,
          S N s * (if (⟨0, by omega⟩ : Fin L) ∈ s then α - a else 0)) +
        (∑ s ∈ sectorFinset L N,
          S N s * (if (⟨L - 1, by omega⟩ : Fin L) ∈ s then δ - a else 0)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [sum_openASEPLKAlpha hL α a δ hs]; ring
  rw [hsum]
  have h1 : (∑ s ∈ sectorFinset L N, S N s * (a * (N : ℝ))) = a * (N : ℝ) := by
    rw [← Finset.sum_mul, ← stateInner_leftSectorVec, hnorm, one_mul]
  have hocc : ∀ (i : Fin L) (c : ℝ),
      (∑ s ∈ sectorFinset L N, S N s * (if i ∈ s then c else 0)) =
        c * siteOccupation i (S N) := by
    intro i c
    rw [mem_sectorSubmodule_iff] at hmem
    rw [siteOccupation_def, Finset.mul_sum, Finset.sum_filter]
    have hA :
        (∑ s ∈ sectorFinset L N, S N s * (if i ∈ s then c else 0)) =
        ∑ s : Finset (Fin L), if s.card = N ∧ i ∈ s then c * S N s else 0 := by
      rw [sectorFinset_def]
      trans ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin L) ↦ s.card = N),
          (if i ∈ s then c * S N s else 0)
      · refine Finset.sum_congr (by ext s; simp) fun s _ ↦ by split_ifs <;> ring
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases hN' : s.card = N <;> by_cases hi : i ∈ s <;> simp [hN', hi]
    have hB :
        (∑ s : Finset (Fin L), if i ∈ s then c * S N s else 0) =
        ∑ s : Finset (Fin L), if s.card = N ∧ i ∈ s then c * S N s else 0 := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hN' : s.card = N <;> simp [hN', hmem s]
    rw [hA, hB]
  rw [h1, hocc ⟨0, by omega⟩ (α - a), hocc ⟨L - 1, by omega⟩ (δ - a)]

/-- General-$q$ sector adsorption rate $A_N$ for the open ASEP-LK with full boundary parameters
$(\alpha, a, \delta)$ in the closed ASEP stationary state ($2 \le L$):
$A_N = a N + (\alpha - a) q^{L - N} \frac{1 - q^N}{1 - q^L} +
(\delta - a) \frac{1 - q^N}{1 - q^L}$. -/
theorem openASEPLKFull_sectorAdsorptionRate {L N : ℕ} (hL : 2 ≤ L) {q : ℝ}
    (hqB : QAnalogue.qBinom q L N ≠ 0) (hqL : 1 - q ^ L ≠ 0) (α a δ : ℝ) :
    sectorAdsorptionRate L (closedASEPStationary L q) (openASEPLKAlpha L α a δ) N =
      a * (N : ℝ) +
        (α - a) * q ^ (L - N) * ((1 - q ^ N) / (1 - q ^ L)) +
        (δ - a) * ((1 - q ^ N) / (1 - q ^ L)) := by
  rw [sectorAdsorptionRate_openASEPLKAlpha_eq_add_siteOccupation hL
    (closedASEPStationary_mem_sectorSubmodule L q N)
    (stateInner_leftSectorVec_closedASEPStationary hqB) α a δ,
    siteOccupation_zero_closedASEPStationary (by omega) hqB hqL,
    siteOccupation_last_closedASEPStationary (by omega) hqB hqL]
  ring

/-- General-$q$ sector desorption rate $B_N$ for the open ASEP-LK with full boundary parameters
$(\gamma, b, \beta)$ in the closed ASEP stationary state ($2 \le L$):
$B_N = b N + (\gamma - b) q^{L - N} \frac{1 - q^N}{1 - q^L} +
(\beta - b) \frac{1 - q^N}{1 - q^L}$. -/
theorem openASEPLKFull_sectorDesorptionRate {L N : ℕ} (hL : 2 ≤ L) {q : ℝ}
    (hqB : QAnalogue.qBinom q L N ≠ 0) (hqL : 1 - q ^ L ≠ 0) (γ b β : ℝ) :
    sectorDesorptionRate L (closedASEPStationary L q) (openASEPLKBeta L γ b β) N =
      b * (N : ℝ) +
        (γ - b) * q ^ (L - N) * ((1 - q ^ N) / (1 - q ^ L)) +
        (β - b) * ((1 - q ^ N) / (1 - q ^ L)) :=
  openASEPLKFull_sectorAdsorptionRate hL hqB hqL γ b β

/-- Closed-form sector adsorption rate $A_N$ for the open ASEP-LK ($\delta = 0$):
$A_N = \frac{a (N - 1) + a q^N + (\alpha - a) q^{L - N} + (a - \alpha - a N) q^L}{1 - q^L}$. -/
theorem openASEPLK_sectorAdsorptionRate {L N : ℕ} (hL : 2 ≤ L) (hN : N ≤ L) {q : ℝ}
    (hqB : QAnalogue.qBinom q L N ≠ 0) (hqL : 1 - q ^ L ≠ 0) (α a : ℝ) :
    sectorAdsorptionRate L (closedASEPStationary L q) (openASEPLKAlpha L α a 0) N =
      (a * ((N : ℝ) - 1) + a * q ^ N + (α - a) * q ^ (L - N) +
        (a - α - a * (N : ℝ)) * q ^ L) / (1 - q ^ L) := by
  rw [openASEPLKFull_sectorAdsorptionRate hL hqB hqL α a 0]
  have hpow : q ^ (L - N) * q ^ N = q ^ L := by rw [← pow_add, Nat.sub_add_cancel hN]
  rw [eq_div_iff hqL]
  calc
    (a * (N : ℝ) + (α - a) * q ^ (L - N) * ((1 - q ^ N) / (1 - q ^ L)) +
        (0 - a) * ((1 - q ^ N) / (1 - q ^ L))) * (1 - q ^ L)
      = a * (N : ℝ) * (1 - q ^ L) +
          (α - a) * q ^ (L - N) * (((1 - q ^ N) / (1 - q ^ L)) * (1 - q ^ L)) +
          (0 - a) * (((1 - q ^ N) / (1 - q ^ L)) * (1 - q ^ L)) := by ring
    _ = a * (N : ℝ) * (1 - q ^ L) + (α - a) * (q ^ (L - N) - q ^ (L - N) * q ^ N) -
          a * (1 - q ^ N) := by rw [div_mul_cancel₀ _ hqL]; ring
    _ = a * ((N : ℝ) - 1) + a * q ^ N + (α - a) * q ^ (L - N) +
          (a - α - a * (N : ℝ)) * q ^ L := by rw [hpow]; ring

/-- Closed-form sector desorption rate $B_N$ for the open ASEP-LK ($\gamma = 0$):
$B_N = \frac{b (N - 1) + \beta + (b - \beta) q^N - b q^{L - N} + (b - b N) q^L}{1 - q^L}$. -/
theorem openASEPLK_sectorDesorptionRate {L N : ℕ} (hL : 2 ≤ L) (hN : N ≤ L) {q : ℝ}
    (hqB : QAnalogue.qBinom q L N ≠ 0) (hqL : 1 - q ^ L ≠ 0) (b β : ℝ) :
    sectorDesorptionRate L (closedASEPStationary L q) (openASEPLKBeta L 0 b β) N =
      (b * ((N : ℝ) - 1) + β + (b - β) * q ^ N - b * q ^ (L - N) +
        (b - b * (N : ℝ)) * q ^ L) / (1 - q ^ L) := by
  rw [openASEPLKFull_sectorDesorptionRate hL hqB hqL 0 b β]
  have hpow : q ^ (L - N) * q ^ N = q ^ L := by rw [← pow_add, Nat.sub_add_cancel hN]
  rw [eq_div_iff hqL]
  calc
    (b * (N : ℝ) + (0 - b) * q ^ (L - N) * ((1 - q ^ N) / (1 - q ^ L)) +
        (β - b) * ((1 - q ^ N) / (1 - q ^ L))) * (1 - q ^ L)
      = b * (N : ℝ) * (1 - q ^ L) +
          (0 - b) * q ^ (L - N) * (((1 - q ^ N) / (1 - q ^ L)) * (1 - q ^ L)) +
          (β - b) * (((1 - q ^ N) / (1 - q ^ L)) * (1 - q ^ L)) := by ring
    _ = b * (N : ℝ) * (1 - q ^ L) - b * (q ^ (L - N) - q ^ (L - N) * q ^ N) +
          (β - b) * (1 - q ^ N) := by rw [div_mul_cancel₀ _ hqL]; ring
    _ = b * ((N : ℝ) - 1) + β + (b - β) * q ^ N - b * q ^ (L - N) +
          (b - b * (N : ℝ)) * q ^ L := by rw [hpow]; ring

/-- Sector adsorption rate $A_N$ for the open ASEP without Langmuir kinetics
($a = \delta = 0$): $A_N = \alpha q^{L - N} \frac{1 - q^N}{1 - q^L}$. -/
theorem openASEP_sectorAdsorptionRate {L N : ℕ} (hL : 2 ≤ L) {q : ℝ}
    (hqB : QAnalogue.qBinom q L N ≠ 0) (hqL : 1 - q ^ L ≠ 0) (α : ℝ) :
    sectorAdsorptionRate L (closedASEPStationary L q) (openASEPLKAlpha L α 0 0) N =
      α * q ^ (L - N) * ((1 - q ^ N) / (1 - q ^ L)) := by
  rw [openASEPLKFull_sectorAdsorptionRate hL hqB hqL α 0 0]; ring

/-- Sector desorption rate $B_N$ for the open ASEP without Langmuir kinetics
($\gamma = b = 0$): $B_N = \beta \frac{1 - q^N}{1 - q^L}$. -/
theorem openASEP_sectorDesorptionRate {L N : ℕ} (hL : 2 ≤ L) {q : ℝ}
    (hqB : QAnalogue.qBinom q L N ≠ 0) (hqL : 1 - q ^ L ≠ 0) (β : ℝ) :
    sectorDesorptionRate L (closedASEPStationary L q) (openASEPLKBeta L 0 0 β) N =
      β * ((1 - q ^ N) / (1 - q ^ L)) := by
  rw [openASEPLKFull_sectorDesorptionRate hL hqB hqL 0 0 β]; ring

private theorem one_sub_pow_ne_zero {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    1 - q ^ n ≠ 0 := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  have hqInt : QAnalogue.qInt q n ≠ 0 := (QCalculus.qInt_pos hq0 (by omega)).ne'
  rw [← QAnalogue.one_sub_mul_qInt]
  exact mul_ne_zero h1q hqInt

private theorem qBinom_succ_mul_one_sub_pow {L K : ℕ} (hL : 1 ≤ L) (q : ℝ) :
    QAnalogue.qBinom q L (K + 1) * (1 - q ^ (K + 1)) =
      QAnalogue.qBinom q L K * (1 - q ^ (L - K)) := by
  obtain ⟨L', rfl⟩ := Nat.exists_eq_add_of_le' hL
  have h1 := QAnalogue.qBinom_succ_mul_qInt q L' K
  have h2 := QAnalogue.qBinom_mul_qInt_sub q L' K
  have h3 : QAnalogue.qBinom q (L' + 1) (K + 1) * QAnalogue.qInt q (K + 1) =
      QAnalogue.qBinom q (L' + 1) K * QAnalogue.qInt q (L' + 1 - K) := h1.trans h2.symm
  rw [← QAnalogue.one_sub_mul_qInt q (K + 1), ← QAnalogue.one_sub_mul_qInt q (L' + 1 - K)]
  calc
    QAnalogue.qBinom q (L' + 1) (K + 1) * ((1 - q) * QAnalogue.qInt q (K + 1))
      = (1 - q) * (QAnalogue.qBinom q (L' + 1) (K + 1) * QAnalogue.qInt q (K + 1)) := by ring
    _ = (1 - q) * (QAnalogue.qBinom q (L' + 1) K * QAnalogue.qInt q (L' + 1 - K)) := by rw [h3]
    _ = QAnalogue.qBinom q (L' + 1) K * ((1 - q) * QAnalogue.qInt q (L' + 1 - K)) := by ring

/-- For the open ASEP without Langmuir kinetics ($2 \le L$, $N \le L$, $\beta \ne 0$, $0 \le q$,
$q \ne 1$), the unnormalized $N$-particle sector weight is
$p_N = (\alpha / \beta)^N \genfrac{[}{]}{0pt}{}{L}{N}_q$. -/
theorem openASEP_sectorWeight {L N : ℕ} (hL : 2 ≤ L) (hN : N ≤ L) (α : ℝ) {β q : ℝ}
    (hβ : β ≠ 0) (hq0 : 0 ≤ q) (hq1 : q ≠ 1) :
    sectorWeight L (closedASEPStationary L q)
        (openASEPLKAlpha L α 0 0) (openASEPLKBeta L 0 0 β) N =
      (α / β) ^ N * QAnalogue.qBinom q L N := by
  have hqL : 1 - q ^ L ≠ 0 := one_sub_pow_ne_zero hq0 hq1 (by omega)
  induction N with
  | zero => simp
  | succ K ih =>
    have hK : K ≤ L := Nat.le_of_succ_le hN
    have hqK1 : 1 - q ^ (K + 1) ≠ 0 := one_sub_pow_ne_zero hq0 hq1 (by omega)
    rw [sectorWeight_succ, ih hK,
      openASEP_sectorAdsorptionRate hL (qBinom_pos_of_nonneg hq0 le_rfl).ne' hqL α,
      openASEP_sectorAdsorptionRate hL (qBinom_pos_of_nonneg hq0 hK).ne' hqL α,
      openASEP_sectorDesorptionRate hL (qBinom_pos_of_nonneg hq0 hN).ne' hqL β]
    have hpow : q ^ (L - K) * q ^ K = q ^ L := by rw [← pow_add, Nat.sub_add_cancel hK]
    have hnum :
        α * q ^ (L - L) * ((1 - q ^ L) / (1 - q ^ L)) -
          α * q ^ (L - K) * ((1 - q ^ K) / (1 - q ^ L)) =
        (α * (1 - q ^ (L - K))) / (1 - q ^ L) := by
      rw [Nat.sub_self, pow_zero, mul_one, eq_div_iff hqL]
      calc
        (α * ((1 - q ^ L) / (1 - q ^ L)) -
            α * q ^ (L - K) * ((1 - q ^ K) / (1 - q ^ L))) * (1 - q ^ L)
          = α * (((1 - q ^ L) / (1 - q ^ L)) * (1 - q ^ L)) -
              α * q ^ (L - K) * (((1 - q ^ K) / (1 - q ^ L)) * (1 - q ^ L)) := by ring
        _ = α * (1 - q ^ L - q ^ (L - K) + q ^ (L - K) * q ^ K) := by
          rw [div_mul_cancel₀ _ hqL, div_mul_cancel₀ _ hqL]; ring
        _ = α * (1 - q ^ (L - K)) := by rw [hpow]; ring
    have hden :
        β * ((1 - q ^ (K + 1)) / (1 - q ^ L)) = (β * (1 - q ^ (K + 1))) / (1 - q ^ L) :=
      mul_div_assoc' β _ _
    rw [hnum, hden, div_div_div_cancel_right₀ hqL]
    have hBK1 : β * (1 - q ^ (K + 1)) ≠ 0 := mul_ne_zero hβ hqK1
    rw [mul_div_assoc', div_eq_iff hBK1]
    have hqB := qBinom_succ_mul_one_sub_pow (by omega : 1 ≤ L) (K := K) q
    calc
      (α / β) ^ K * QAnalogue.qBinom q L K * (α * (1 - q ^ (L - K)))
        = (α / β) ^ K * α * (QAnalogue.qBinom q L (K + 1) * (1 - q ^ (K + 1))) := by
        linear_combination -((α / β) ^ K * α) * hqB
      _ = (α / β) ^ K * (α / β * β) * (QAnalogue.qBinom q L (K + 1) * (1 - q ^ (K + 1))) := by
        rw [div_mul_cancel₀ α hβ]
      _ = (α / β) ^ (K + 1) * QAnalogue.qBinom q L (K + 1) * (β * (1 - q ^ (K + 1))) := by
        rw [pow_succ]; ring

/-- Leading-order stationary state of the open ASEP without Langmuir kinetics ($2 \le L$,
$\beta \ne 0$, $0 \le q$, $q \ne 1$):
$\lvert S \rangle = \big(\sum_{N=0}^L (\alpha / \beta)^N
\genfrac{[}{]}{0pt}{}{L}{N}_q\big)^{-1} \sum_{N=0}^L (\alpha / \beta)^N
\genfrac{[}{]}{0pt}{}{L}{N}_q \lvert S_N \rangle$. -/
theorem openASEP_leadingStationaryState {L : ℕ} (hL : 2 ≤ L) (α : ℝ) {β q : ℝ}
    (hβ : β ≠ 0) (hq0 : 0 ≤ q) (hq1 : q ≠ 1) :
    leadingStationaryState L (closedASEPStationary L q)
        (openASEPLKAlpha L α 0 0) (openASEPLKBeta L 0 0 β) =
      (∑ N ∈ Finset.range (L + 1), (α / β) ^ N * QAnalogue.qBinom q L N)⁻¹ •
        ∑ N ∈ Finset.range (L + 1),
          ((α / β) ^ N * QAnalogue.qBinom q L N) • closedASEPStationary L q N := by
  rw [leadingStationaryState_def]
  have hsum :
      (∑ N ∈ Finset.range (L + 1),
        sectorWeight L (closedASEPStationary L q)
          (openASEPLKAlpha L α 0 0) (openASEPLKBeta L 0 0 β) N) =
      ∑ N ∈ Finset.range (L + 1), (α / β) ^ N * QAnalogue.qBinom q L N :=
    Finset.sum_congr rfl fun N hN ↦
      openASEP_sectorWeight hL (Nat.le_of_lt_succ (Finset.mem_range.mp hN)) α hβ hq0 hq1
  rw [hsum]
  congr 1
  exact Finset.sum_congr rfl fun N hN ↦ by
    rw [openASEP_sectorWeight hL (Nat.le_of_lt_succ (Finset.mem_range.mp hN)) α hβ hq0 hq1]

/-- Pointwise configuration probability of the open ASEP leading-order stationary state:
$\langle s \vert S \rangle = \big(\sum_{N=0}^L (\alpha / \beta)^N
\genfrac{[}{]}{0pt}{}{L}{N}_q\big)^{-1} (\alpha / \beta)^{\lvert s \rvert}
q^{\mathrm{asepExponent}\,L\,s}$. -/
theorem openASEP_leadingStationaryState_apply {L : ℕ} (hL : 2 ≤ L) (α : ℝ) {β q : ℝ}
    (hβ : β ≠ 0) (hq0 : 0 ≤ q) (hq1 : q ≠ 1) (s : Finset (Fin L)) :
    leadingStationaryState L (closedASEPStationary L q)
        (openASEPLKAlpha L α 0 0) (openASEPLKBeta L 0 0 β) s =
      (∑ N ∈ Finset.range (L + 1), (α / β) ^ N * QAnalogue.qBinom q L N)⁻¹ *
        ((α / β) ^ s.card * asepUnnormWeight L q s) := by
  rw [openASEP_leadingStationaryState hL α hβ hq0 hq1]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, closedASEPStationary_apply]
  congr 1
  have hs : s.card ≤ L := card_finset_le L s
  have hmem : s.card ∈ Finset.range (L + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hs)
  rw [Finset.sum_eq_single s.card]
  · simp only [↓reduceIte]
    have hqB : QAnalogue.qBinom q L s.card ≠ 0 := (qBinom_pos_of_nonneg hq0 hs).ne'
    calc
      (α / β) ^ s.card * QAnalogue.qBinom q L s.card *
          ((QAnalogue.qBinom q L s.card)⁻¹ * asepUnnormWeight L q s)
        = (α / β) ^ s.card *
            (QAnalogue.qBinom q L s.card * (QAnalogue.qBinom q L s.card)⁻¹) *
            asepUnnormWeight L q s := by ring
      _ = (α / β) ^ s.card * asepUnnormWeight L q s := by rw [mul_inv_cancel₀ hqB, mul_one]
  · intro N _ hNs; simp [Ne.symm hNs]
  · intro hnot; exact False.elim (hnot hmem)

/-- Terminating ${}_2\phi_0$ basic hypergeometric representation of the open ASEP normalization
sum: $\sum_{N=0}^L (\alpha / \beta)^N \genfrac{[}{]}{0pt}{}{L}{N}_q =
{}_2\phi_0(q^{-L}, 0; -; q, (\alpha / \beta) q^L)$. -/
theorem sum_pow_mul_qBinom_eq_basicHypergeom (L : ℕ) (α β : ℝ) {q : ℝ}
    (hq : q ≠ 0) (hP : ∀ k ≤ L, TauCeti.qPochhammer q q k ≠ 0) :
    ∑ N ∈ Finset.range (L + 1), (α / β) ^ N * QAnalogue.qBinom q L N =
      QCalculus.basicHypergeom ![(q ^ L)⁻¹, 0] ![] q ((α / β) * q ^ L) := by
  rw [QCalculus.basicHypergeom_eq_sum_range_of_inv_pow ![] hq ((α / β) * q ^ L) L 0 rfl]
  refine Finset.sum_congr rfl fun N hN ↦ ?_
  rw [Finset.mem_range] at hN
  have hNL : N ≤ L := Nat.le_of_lt_succ hN
  have hPN : TauCeti.qPochhammer q q N ≠ 0 := hP N hNL
  have hPLN : TauCeti.qPochhammer q q (L - N) ≠ 0 := hP (L - N) (Nat.sub_le L N)
  rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_two, Fin.prod_univ_zero, mul_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, TauCeti.qPochhammer_zero_left, mul_one]
  have hexp : ((1 : ℤ) + (0 : ℕ) - (2 : ℕ)) = (-1 : ℤ) := rfl
  rw [hexp, zpow_neg_one, QCalculus.qPochhammer_inv_pow_eq hq hNL hPLN,
    QCalculus.qBinom_eq_qPochhammer_div hNL hPN hPLN, mul_pow, ← pow_mul]
  have hsign : (-1 : ℝ) ^ N * q ^ (N.choose 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero N (by norm_num)) (pow_ne_zero _ hq)
  have hqLN : q ^ (L * N) ≠ 0 := pow_ne_zero (L * N) hq
  field_simp [hPN, hPLN, hsign, hqLN]

/-- Specialization of `sum_pow_mul_qBinom_eq_basicHypergeom` for $0 < q < 1$. -/
theorem sum_pow_mul_qBinom_eq_basicHypergeom_of_pos_of_lt_one (L : ℕ) (α β : ℝ) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) :
    ∑ N ∈ Finset.range (L + 1), (α / β) ^ N * QAnalogue.qBinom q L N =
      QCalculus.basicHypergeom ![(q ^ L)⁻¹, 0] ![] q ((α / β) * q ^ L) := by
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0.le]; exact hq1
  exact sum_pow_mul_qBinom_eq_basicHypergeom L α β hq0.ne'
    (fun k _ ↦ QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hnorm k)

end

end Papers.arxiv_2406_02675
