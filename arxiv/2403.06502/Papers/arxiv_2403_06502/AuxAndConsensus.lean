module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kananart Kuwaranancharoen, Lei Xin, Shreyas
   Sundaram, "Scalable Distributed Optimization of Multi-Dimensional Functions Despite Byzantine
   Adversaries", arXiv:2403.06502 (v2), https://arxiv.org/abs/2403.06502v2, DOI:
   https://doi.org/10.1109/TSIPN.2024.3379844. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06502.GraphRobustness
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Auxiliary Point Exponential Convergence and State Consensus

Formalizes `prop: aux convergence` (rate, limit `y[∞]`, hyper-rectangle invariance, sharp
exponential convergence, Line-2 prefactor identity, and `𝐃[0] = 0` counterexample) and
`thm: consensus` (`lim_{k → ∞} ‖x_i[k] - x_j[k]‖ = 0`) from `arXiv:2403.06502v2`.

## Main declarations

- `Papers.arxiv_2403_06502.auxContraction_mem_Ico`, `Papers.arxiv_2403_06502.auxRate_pos`
- `Papers.arxiv_2403_06502.omega_le_one_of_isAuxTrajectory`,
  `Papers.arxiv_2403_06502.omega_le_one_of_isDMMTrajectory`,
  `Papers.arxiv_2403_06502.omega_le_one_of_isDFTrajectory`
- `Papers.arxiv_2403_06502.auxLimit`, `Papers.arxiv_2403_06502.auxLimit_spec`,
  `Papers.arxiv_2403_06502.eq_auxLimit_of_tendsto`, `Papers.arxiv_2403_06502.aux_convergence`
- `Papers.arxiv_2403_06502.auxPrefactor_eq_of_init`,
  `Papers.arxiv_2403_06502.auxPrefactor_eq_norm_sub_of_init`,
  `Papers.arxiv_2403_06502.aux_convergence_strict_ineq_counterexample`
- `Papers.arxiv_2403_06502.dmm_consensus`
-/

public section

namespace Papers.arxiv_2403_06502

open Filter Topology

section RateBounds

variable {V : Type*}

/-- For `ω ∈ (0, 1]`, the contraction factor `γ = 1 - ω^{|ℛ| - 1} / 2` lies in `[1 / 2, 1)`. -/
theorem auxContraction_mem_Ico {A : Set V} {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≤ 1) :
    auxContraction A ω ∈ Set.Ico (1 / 2) 1 := by
  rw [auxContraction_def]
  have := pow_pos hω0 (Aᶜ.ncard - 1); have := pow_le_one₀ hω0.le hω1 (n := Aᶜ.ncard - 1)
  exact ⟨by linarith, by linarith⟩

/-- When `|ℛ| ≥ 2` and `ω ∈ (0, 1]`, `α = (|ℛ| - 1)⁻¹ log(1 / γ)` is strictly positive. -/
theorem auxRate_pos {A : Set V} {ω : ℝ} (hR : 2 ≤ Aᶜ.ncard) (hω0 : 0 < ω) (hω1 : ω ≤ 1) :
    0 < auxRate A ω := by
  obtain ⟨_, hγ_lt⟩ := auxContraction_mem_Ico (A := A) hω0 hω1
  have : (2 : ℝ) ≤ (Aᶜ.ncard : ℝ) := Nat.ofNat_le_cast.mpr hR; rw [auxRate_def]
  exact mul_pos (inv_pos.mpr (by linarith)) (Real.log_pos (one_lt_one_div (by linarith) hγ_lt))

/-- Along any auxiliary trajectory (`d > 0`, `Aᶜ.Nonempty`), `ω ≤ 1`. -/
theorem omega_le_one_of_isAuxTrajectory [Fintype V] {d : ℕ} {G : Digraph V} {A : Set V}
    {F : ℕ} {ω : ℝ} {y : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {yAdv : ℕ → V → V → EuclideanSpace ℝ (Fin d)}
    (hd : 0 < d) (hR : Aᶜ.Nonempty) (hAux : IsAuxTrajectory G A F ω y yAdv) : ω ≤ 1 :=
  let ⟨i₀, hi₀⟩ := hR
  let ⟨_, _, hY, hw, _⟩ := isAuxStep_iff.mp ((isAuxTrajectory_iff.mp hAux).2 0) i₀ hi₀ ⟨0, hd⟩
  hw.omega_le_one hY.self_mem

/-- Along any Simultaneous Distance-MinMax Filtering trajectory (`Aᶜ.Nonempty`), `ω ≤ 1`. -/
theorem omega_le_one_of_isDMMTrajectory [Fintype V] {d : ℕ} {G : Digraph V} {A : Set V}
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {η : ℕ → ℝ} {F : ℕ} {ω : ℝ}
    {x z g y : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {xAdv yAdv : ℕ → V → V → EuclideanSpace ℝ (Fin d)}
    (hR : Aᶜ.Nonempty) (hTraj : IsDMMTrajectory G A f η F ω x z g y xAdv yAdv) : ω ≤ 1 :=
  let ⟨i₀, hi₀⟩ := hR
  let ⟨⟨_, _, _, hDist, hMm, hw, _⟩, _, _⟩ :=
    (isDMMStep_iff.mp ((isDMMTrajectory_iff.mp hTraj).2 0)).2 i₀ hi₀
  hw.omega_le_one (hMm.self_mem hDist.self_mem)

/-- Along any Simultaneous Distance Filtering trajectory (`Aᶜ.Nonempty`), `ω ≤ 1`. -/
theorem omega_le_one_of_isDFTrajectory [Fintype V] {d : ℕ} {G : Digraph V} {A : Set V}
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {η : ℕ → ℝ} {F : ℕ} {ω : ℝ}
    {x z g y : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {xAdv yAdv : ℕ → V → V → EuclideanSpace ℝ (Fin d)}
    (hR : Aᶜ.Nonempty) (hTraj : IsDFTrajectory G A f η F ω x z g y xAdv yAdv) : ω ≤ 1 :=
  let ⟨i₀, hi₀⟩ := hR
  let ⟨⟨_, _, hDist, hw, _⟩, _, _⟩ :=
    (isDFStep_iff.mp ((isDFTrajectory_iff.mp hTraj).2 0)).2 i₀ hi₀
  hw.omega_le_one hDist.self_mem

end RateBounds

section ScalarContractionEngine

variable {V : Type*}

private noncomputable abbrev regSup (A : Set V) (u : V → ℝ) : ℝ := sSup (u '' Aᶜ)
private noncomputable abbrev regInf (A : Set V) (u : V → ℝ) : ℝ := sInf (u '' Aᶜ)
private lemma regInf_le [Finite V] {A : Set V} {u : V → ℝ} {i : V} (hi : i ∈ Aᶜ) :
    regInf A u ≤ u i := csInf_le (Set.toFinite _).bddBelow (Set.mem_image_of_mem u hi)
private lemma le_regSup [Finite V] {A : Set V} {u : V → ℝ} {i : V} (hi : i ∈ Aᶜ) :
    u i ≤ regSup A u := le_csSup (Set.toFinite _).bddAbove (Set.mem_image_of_mem u hi)
private lemma regInf_le_regSup [Finite V] {A : Set V} {u : V → ℝ} (hR : Aᶜ.Nonempty) :
    regInf A u ≤ regSup A u := let ⟨_, hi⟩ := hR; (regInf_le hi).trans (le_regSup hi)
private lemma regSup_le_iff [Finite V] {A : Set V} {u : V → ℝ} {B : ℝ} (hR : Aᶜ.Nonempty) :
    regSup A u ≤ B ↔ ∀ i ∈ Aᶜ, u i ≤ B := by
  simpa only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] using
    csSup_le_iff (Set.toFinite (u '' Aᶜ)).bddAbove (hR.image u)
private lemma le_regInf_iff [Finite V] {A : Set V} {u : V → ℝ} {B : ℝ} (hR : Aᶜ.Nonempty) :
    B ≤ regInf A u ↔ ∀ i ∈ Aᶜ, B ≤ u i := by
  simpa only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] using
    le_csInf_iff (Set.toFinite (u '' Aᶜ)).bddBelow (hR.image u)

private lemma weighted_sum_signed_bound [Fintype V] {G : Digraph V} {A U S : Set V} {F : ℕ}
    {ω M_bd B : ℝ} {state : V → ℝ} {i jStar : V} {w val : V → ℝ} {Vrem : Set V}
    (hFLoc : IsFLocal G A F) (hi : i ∈ Aᶜ) (hU : U ⊆ inClosedNeighborhood G i)
    (hRem : IsCoordMinMaxRemoved U val i F Vrem) (hS : S ⊆ U \ Vrem) (hiS : i ∈ S)
    (hreg : ∀ r ∈ Aᶜ, val r = state r) (hw : IsSupportedWeight ω S w)
    (sg : ℝ) (hsg : sg = 1 ∨ sg = -1) (hM_bd : ∀ r ∈ Aᶜ, sg * state r ≤ M_bd)
    (hBM : B ≤ M_bd) (hjStar : jStar ∈ S) (hj_le : sg * val jStar ≤ B) :
    sg * (∑ j : V, w j * val j) ≤ ω * B + (1 - ω) * M_bd := by
  classical
  obtain ⟨remHi, remLo, hHi, hLo, hVrem⟩ := isCoordMinMaxRemoved_iff.mp hRem
  obtain ⟨rHi, hrHi, hrHi_le⟩ := exists_regular_le_of_isUpperTrim hFLoc hi hU hHi
    (fun q hq ↦ ⟨(hS hq).1, fun h ↦ (hS hq).2 (hVrem ▸ Or.inl h)⟩) ⟨i, hiS⟩
  obtain ⟨rLo, hrLo, hrLo_ge⟩ := exists_regular_ge_of_isLowerTrim hFLoc hi hU hLo
    (fun q hq ↦ ⟨(hS hq).1, fun h ↦ (hS hq).2 (hVrem ▸ Or.inr h)⟩) ⟨i, hiS⟩
  have hM : ∀ j ∈ S, sg * val j ≤ M_bd := fun j hj ↦ by
    rcases hsg with rfl | rfl
    · have hr : rHi ∈ Aᶜ := hrHi.elim (· ▸ hi) (·.2)
      simpa using ((hrHi_le j hj).trans_eq (hreg rHi hr)).trans (by simpa using hM_bd rHi hr)
    · have hr : rLo ∈ Aᶜ := hrLo.elim (· ▸ hi) (·.2)
      linarith [hrLo_ge j hj, hreg rLo hr, hM_bd rLo hr]
  obtain ⟨hw_nn, _, _, hw_ge⟩ := isSupportedWeight_iff.mp hw
  have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ w j * (sg * val j))
    (Finset.mem_univ jStar)
  have herase : ∑ j ∈ Finset.univ.erase jStar, w j * (sg * val j) ≤ (1 - w jStar) * M_bd := by
    rw [← show ∑ j ∈ Finset.univ.erase jStar, w j = 1 - w jStar by
      linarith [Finset.add_sum_erase Finset.univ w (Finset.mem_univ jStar)], Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ if hj : j ∈ S then mul_le_mul_of_nonneg_left (hM j hj)
      (hw_nn j) else by rw [hw.eq_zero_of_notMem hj, zero_mul, zero_mul]
  have := mul_le_mul_of_nonneg_left hj_le (hw_nn jStar)
  have := mul_le_mul_of_nonneg_right (hw_ge jStar hjStar) (sub_nonneg.mpr hBM)
  rw [Finset.mul_sum, show ∑ j : V, sg * (w j * val j) = ∑ j : V, w j * (sg * val j) from
    Finset.sum_congr rfl fun _ _ ↦ by ring]; linarith

private lemma exists_survivor_of_reachable [Finite V] {G : Digraph V} {A : Set V} {F k : ℕ}
    {J₁ Bad : Set V} {i : V} (hFLoc : IsFLocal G A F) (hi : i ∈ Aᶜ)
    (hreach : k + F + 1 ≤ (G.inNeighborSet i \ J₁).ncard) (hBad : Bad.ncard ≤ k) :
    ∃ jStar ∈ G.inNeighborSet i ∩ (Aᶜ \ J₁), jStar ∉ Bad := by
  classical
  let C : Set V := G.inNeighborSet i ∩ (Aᶜ \ J₁)
  have hsub : G.inNeighborSet i \ J₁ ⊆ (G.inNeighborSet i ∩ A) ∪ C := fun j ⟨h1, h2⟩ ↦
    if hjA : j ∈ A then Or.inl ⟨h1, hjA⟩ else Or.inr ⟨h1, hjA, h2⟩
  have := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  have := isFLocal_iff.mp hFLoc i hi; by_contra hnone; push Not at hnone
  have := Set.ncard_le_ncard (fun j hj ↦ hnone j hj : C ⊆ Bad) (Set.toFinite Bad); omega

private lemma isCoordMinMaxRemoved_signed {U : Set V} {val : V → ℝ} {i : V} {F : ℕ}
    {Vrem : Set V} (hRem : IsCoordMinMaxRemoved U val i F Vrem) {sg : ℝ} (hsg : sg = 1 ∨ sg = -1) :
    ∃ remKeep remDrop : Set V, remKeep.ncard ≤ F ∧ remDrop.ncard ≤ F ∧
      (∀ q ∈ remKeep, sg * val i < sg * val q) ∧ Vrem = remKeep ∪ remDrop := by
  obtain ⟨remHi, remLo, hHi, hLo, hVrem⟩ := isCoordMinMaxRemoved_iff.mp hRem
  rcases hsg with rfl | rfl
  · exact ⟨remHi, remLo, (isUpperTrim_iff.mp hHi).2.1, (isLowerTrim_iff.mp hLo).2.1,
      fun q hq ↦ by simpa using ((isUpperTrim_iff.mp hHi).1 hq).2, hVrem⟩
  · exact ⟨remLo, remHi, (isLowerTrim_iff.mp hLo).2.1, (isUpperTrim_iff.mp hHi).2.1,
      fun q hq ↦ by have := ((isLowerTrim_iff.mp hLo).1 hq).2; linarith,
      hVrem.trans (Set.union_comm remHi remLo)⟩

private structure SignedMinMaxSeq (A : Set V) (ω : ℝ) (u : ℕ → V → ℝ) (ε : ℕ → ℝ) : Prop where
  omega_pos : 0 < ω
  omega_le_one : ω ≤ 1
  eps_nonneg : ∀ t : ℕ, 0 ≤ ε t
  keep_signed : ∀ (sg : ℝ), sg = 1 ∨ sg = -1 → ∀ (t : ℕ) (M_bd B : ℝ),
    (∀ r ∈ Aᶜ, sg * u t r ≤ M_bd) → B ≤ M_bd →
    ∀ i ∈ Aᶜ, sg * u t i ≤ B → sg * u (t + 1) i ≤ ω * B + (1 - ω) * M_bd + ε t
  penetrate_signed : ∀ (t : ℕ) (m_bd M_bd B_lo B_hi : ℝ),
    (∀ r ∈ Aᶜ, m_bd ≤ u t r ∧ u t r ≤ M_bd) → m_bd ≤ B_lo → B_lo ≤ B_hi → B_hi ≤ M_bd →
    {r ∈ Aᶜ | B_hi < u t r}.Nonempty → {r ∈ Aᶜ | u t r < B_lo}.Nonempty →
      (∃ i ∈ Aᶜ, B_hi < u t i ∧ u (t + 1) i ≤ ω * B_hi + (1 - ω) * M_bd + ε t) ∨
      (∃ i ∈ Aᶜ, u t i < B_lo ∧ (-1) * u (t + 1) i ≤ ω * (-B_lo) + (1 - ω) * (-m_bd) + ε t)

private lemma signed_bound_add {A : Set V} {ω : ℝ} {u : ℕ → V → ℝ} {ε : ℕ → ℝ}
    (hSeq : SignedMinMaxSeq A ω u ε) (sg : ℝ) (hsg : sg = 1 ∨ sg = -1) {k : ℕ} {B : ℝ}
    (hB : ∀ r ∈ Aᶜ, sg * u k r ≤ B) (s : ℕ) :
    ∀ r ∈ Aᶜ, sg * u (k + s) r ≤ B + ∑ j ∈ Finset.range s, ε (k + j) := by
  induction s with
  | zero => simpa using hB
  | succ s ih =>
    intro r hr; rw [Finset.sum_range_succ, ← add_assoc]
    have := hSeq.keep_signed sg hsg (k + s) _ _ ih le_rfl r hr (ih r hr); linarith

private lemma regBounds_add_of_signed [Finite V] {A : Set V} {ω : ℝ} {u : ℕ → V → ℝ}
    {ε : ℕ → ℝ} (hR : Aᶜ.Nonempty) (hSeq : SignedMinMaxSeq A ω u ε) (k s : ℕ) :
    regSup A (u (k + s)) ≤ regSup A (u k) + ∑ r ∈ Finset.range s, ε (k + r) ∧
    regInf A (u k) - ∑ r ∈ Finset.range s, ε (k + r) ≤ regInf A (u (k + s)) :=
  ⟨(regSup_le_iff hR).mpr fun r hr ↦ by
      simpa using signed_bound_add hSeq 1 (Or.inl rfl) (B := regSup A (u k))
        (fun i hi ↦ by simpa using le_regSup (u := u k) hi) s r hr,
   (le_regInf_iff hR).mpr fun r hr ↦ by
      have hbd := signed_bound_add hSeq (-1) (Or.inr rfl) (B := -regInf A (u k))
        (fun i hi ↦ by linarith [regInf_le (u := u k) hi]) s r hr; linarith⟩

private lemma signed_penetrate_of_robust {G : Digraph V} {A : Set V}
    {r_rob : ℕ} {ω : ℝ} {u : ℕ → V → ℝ} {ε : ℕ → ℝ} (hRob : IsRRobust G r_rob)
    (hstep : ∀ (t : ℕ) (sg : ℝ), sg = 1 ∨ sg = -1 → ∀ (B M_sg : ℝ) (J : Set V),
      (∀ r, r ∈ J ↔ r ∈ Aᶜ ∧ B < sg * u t r) → (∀ r ∈ Aᶜ, sg * u t r ≤ M_sg) →
      B ≤ M_sg → IsRReachable G r_rob J →
      ∃ i ∈ Aᶜ, B < sg * u t i ∧ sg * u (t + 1) i ≤ ω * B + (1 - ω) * M_sg + ε t) :
    ∀ (t : ℕ) (m_bd M_bd B_lo B_hi : ℝ),
      (∀ r ∈ Aᶜ, m_bd ≤ u t r ∧ u t r ≤ M_bd) → m_bd ≤ B_lo → B_lo ≤ B_hi → B_hi ≤ M_bd →
      {r ∈ Aᶜ | B_hi < u t r}.Nonempty → {r ∈ Aᶜ | u t r < B_lo}.Nonempty →
        (∃ i ∈ Aᶜ, B_hi < u t i ∧ u (t + 1) i ≤ ω * B_hi + (1 - ω) * M_bd + ε t) ∨
        (∃ i ∈ Aᶜ, u t i < B_lo ∧ (-1) * u (t + 1) i ≤ ω * (-B_lo) + (1 - ω) * (-m_bd) + ε t) := by
  intro t m_bd M_bd B_lo B_hi hbd hmB _ hB_M hneM hnem
  set JM := {r ∈ Aᶜ | B_hi < u t r}; set Jm := {r ∈ Aᶜ | u t r < B_lo}
  rcases isRRobust_iff.mp hRob JM Jm (Set.disjoint_left.mpr fun r ⟨_, h1⟩ ⟨_, h2⟩ ↦ by linarith)
      hneM hnem with h1 | h2
  · obtain ⟨i, hiA, h1, h2⟩ := hstep t 1 (Or.inl rfl) B_hi M_bd JM (fun _ ↦ by simp [JM])
      (fun r hr ↦ by simpa using (hbd r hr).2) hB_M h1
    exact Or.inl ⟨i, hiA, by simpa using h1, by simpa using h2⟩
  · obtain ⟨i, hiA, h1, h2⟩ := hstep t (-1) (Or.inr rfl) (-B_lo) (-m_bd) Jm (fun _ ↦ by simp [Jm])
      (fun r hr ↦ by linarith [(hbd r hr).1]) (neg_le_neg hmB) h2
    exact Or.inr ⟨i, hiA, by linarith, h2⟩

private theorem diam_contraction_of_signed [Finite V] {A : Set V} {ω : ℝ} {u : ℕ → V → ℝ}
    {ε : ℕ → ℝ} (hcard : 2 ≤ Aᶜ.ncard) (hSeq : SignedMinMaxSeq A ω u ε) (k : ℕ) :
    regSup A (u (k + (Aᶜ.ncard - 1))) - regInf A (u (k + (Aᶜ.ncard - 1))) ≤
      auxContraction A ω * (regSup A (u k) - regInf A (u k)) +
        2 * ∑ s ∈ Finset.range (Aᶜ.ncard - 1), ε (k + s) := by
  have hR : Aᶜ.Nonempty := (Set.ncard_pos (Set.toFinite Aᶜ)).mp (by omega)
  set T := Aᶜ.ncard - 1; set M0 := regSup A (u k); set m0 := regInf A (u k); set D0 := M0 - m0
  have hD0 : 0 ≤ D0 := sub_nonneg.mpr (regInf_le_regSup hR)
  let P : ℕ → ℝ := fun s ↦ ∑ r ∈ Finset.range s, ε (k + r)
  let ζ : ℕ → ℝ := fun s ↦ ω ^ s * (D0 / 2)
  have hζ : ∀ s, 0 ≤ ζ s := fun s ↦ mul_nonneg (pow_nonneg hSeq.omega_pos.le s) (by linarith)
  let U : ℕ → ℝ := fun s ↦ M0 - ζ s + P s; let L : ℕ → ℝ := fun s ↦ m0 + ζ s - P s
  let JM : ℕ → Set V := fun s ↦ {r ∈ Aᶜ | U s < u (k + s) r}
  let Jm : ℕ → Set V := fun s ↦ {r ∈ Aᶜ | u (k + s) r < L s}
  have hLU : ∀ s, L s ≤ U s := fun s ↦ by
    have := mul_nonneg hD0 (sub_nonneg.mpr
      (pow_le_one₀ hSeq.omega_pos.le hSeq.omega_le_one (n := s)))
    have := Finset.sum_nonneg (s := Finset.range s) fun r _ ↦ hSeq.eps_nonneg (k + r)
    nlinarith [show U s - L s = D0 * (1 - ω ^ s) + 2 * P s by dsimp only [U, L, ζ, D0]; ring]
  have hU_step : ∀ s, ω * U s + (1 - ω) * (M0 + P s) + ε (k + s) = U (s + 1) := fun s ↦ by
    simp only [U, ζ, P, Finset.sum_range_succ, pow_succ]; ring
  have hL_step : ∀ s, ω * (-L s) + (1 - ω) * (-(m0 - P s)) + ε (k + s) = -L (s + 1) := fun s ↦ by
    simp only [L, ζ, P, Finset.sum_range_succ, pow_succ]; ring
  have hJM_sub : ∀ s, JM (s + 1) ⊆ JM s := fun s i ⟨hiA, hi_gt⟩ ↦ ⟨hiA, by_contra fun hle ↦ by
    have hk := hSeq.keep_signed 1 (Or.inl rfl) (k + s) (M0 + P s) (U s)
      (fun r hr ↦ by simpa using (le_regSup hr).trans (regBounds_add_of_signed hR hSeq k s).1)
      (by dsimp only [U]; linarith [hζ s]) i hiA (by simpa using not_lt.mp hle)
    rw [hU_step s, show k + s + 1 = k + (s + 1) by omega] at hk; linarith⟩
  have hJm_sub : ∀ s, Jm (s + 1) ⊆ Jm s := fun s i ⟨hiA, hi_lt⟩ ↦ ⟨hiA, by_contra fun hge ↦ by
    have hk := hSeq.keep_signed (-1) (Or.inr rfl) (k + s) (-(m0 - P s)) (-L s)
      (fun r hr ↦ by
        linarith [regInf_le (u := u (k + s)) hr, (regBounds_add_of_signed hR hSeq k s).2])
      (by dsimp only [L]; linarith [hζ s]) i hiA (by linarith [not_lt.mp hge])
    rw [hL_step s, show k + s + 1 = k + (s + 1) by omega] at hk; linarith⟩
  have hshrink : ∀ s, (JM s).Nonempty → (Jm s).Nonempty →
      (JM (s + 1)).ncard + (Jm (s + 1)).ncard < (JM s).ncard + (Jm s).ncard := fun s hM hm ↦ by
    have hbd := regBounds_add_of_signed hR hSeq k s
    rcases hSeq.penetrate_signed (k + s) (m0 - P s) (M0 + P s) (L s) (U s)
      (fun r hr ↦ ⟨hbd.2.trans (regInf_le hr), (le_regSup hr).trans hbd.1⟩)
      (by dsimp only [L]; linarith [hζ s]) (hLU s) (by dsimp only [U]; linarith [hζ s])
      hM hm with ⟨i, hiA, h1, h2⟩ | ⟨i, hiA, h1, h2⟩
    · rw [hU_step s, show k + s + 1 = k + (s + 1) by omega] at h2
      have := Set.ncard_lt_ncard ⟨hJM_sub s, fun hs ↦
        by obtain ⟨_, h⟩ := hs ⟨hiA, h1⟩; linarith⟩ (Set.toFinite _)
      have := Set.ncard_le_ncard (hJm_sub s) (Set.toFinite _); omega
    · rw [hL_step s, show k + s + 1 = k + (s + 1) by omega] at h2
      have := Set.ncard_lt_ncard ⟨hJm_sub s, fun hs ↦
        by obtain ⟨_, h⟩ := hs ⟨hiA, h1⟩; linarith⟩ (Set.toFinite _)
      have := Set.ncard_le_ncard (hJM_sub s) (Set.toFinite _); omega
  have hempty : JM T = ∅ ∨ Jm T = ∅ := by
    by_contra hboth; push Not at hboth; obtain ⟨hneM, hnem⟩ := hboth
    have hmono : ∀ (G : ℕ → Set V), (∀ s, G (s + 1) ⊆ G s) → ∀ a b, a ≤ b → G b ⊆ G a :=
      fun _ hG _ b hab ↦ Nat.le_induction .rfl (fun _ _ ih ↦ (hG _).trans ih) b hab
    have hsum : ∀ s ≤ T, (JM s).ncard + (Jm s).ncard + s ≤ (JM 0).ncard + (Jm 0).ncard := by
      intro s hs; induction s with
      | zero => omega
      | succ s ih =>
        have hsl := Nat.le_of_succ_le hs; have := ih hsl
        have := hshrink s (hneM.mono (hmono JM hJM_sub s T hsl))
          (hnem.mono (hmono Jm hJm_sub s T hsl)); omega
    have hdisj : Disjoint (JM 0) (Jm 0) :=
      Set.disjoint_left.mpr fun r ⟨_, h1'⟩ ⟨_, h2'⟩ ↦ by linarith [hLU 0]
    have h0 := (Set.ncard_le_ncard (fun r hr ↦ hr.elim (·.1) (·.1) : JM 0 ∪ Jm 0 ⊆ Aᶜ)
      (Set.toFinite Aᶜ)).trans_eq' (Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _))
    have := (Set.ncard_pos (Set.toFinite (JM T))).mpr hneM
    have := (Set.ncard_pos (Set.toFinite (Jm T))).mpr hnem; have := hsum T le_rfl; omega
  rw [auxContraction_def]
  rcases hempty with hJMT | hJmT
  · have := (regSup_le_iff hR).mpr fun r hr ↦ le_of_not_gt fun hgt ↦ hJMT.subset ⟨hr, hgt⟩
    linarith [(regBounds_add_of_signed hR hSeq k T).2, show U T - (m0 - P T) =
      (1 - ω ^ (Aᶜ.ncard - 1) / 2) * D0 + 2 * P T by dsimp only [U, ζ, T, D0]; ring]
  · have := (le_regInf_iff hR).mpr fun r hr ↦ le_of_not_gt fun hlt ↦ hJmT.subset ⟨hr, hlt⟩
    linarith [(regBounds_add_of_signed hR hSeq k T).1, show (M0 + P T) - L T =
      (1 - ω ^ (Aᶜ.ncard - 1) / 2) * D0 + 2 * P T by dsimp only [L, ζ, T, D0]; ring]

private theorem signedMinMaxSeq_of_isAuxTrajectory [Fintype V] {d : ℕ} {G : Digraph V}
    {A : Set V} {F : ℕ} {ω : ℝ} {y : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {yAdv : ℕ → V → V → EuclideanSpace ℝ (Fin d)} (hFLoc : IsFLocal G A F)
    (hRob : IsRRobust G (2 * F + 1)) (hR : Aᶜ.Nonempty)
    (hAux : IsAuxTrajectory G A F ω y yAdv) (ℓ : Fin d) :
    SignedMinMaxSeq A ω (fun t i ↦ (y t i).ofLp ℓ) (fun _ ↦ 0) := by
  obtain ⟨hω_pos, hSteps⟩ := isAuxTrajectory_iff.mp hAux
  have hstep (sg : ℝ) (hsg : sg = 1 ∨ sg = -1) (t : ℕ) (M_bd B : ℝ) (i jStar : V) (hi : i ∈ Aᶜ)
      {Ymm : Set V} {wy : V → ℝ}
      (hY : IsScalarMinMaxFilteredSet G F (receivedVec A (y t) (yAdv t) i · |>.ofLp ℓ) i Ymm)
      (hw : IsSupportedWeight ω Ymm wy)
      (hy : (y (t + 1) i).ofLp ℓ = ∑ j : V, wy j * (receivedVec A (y t) (yAdv t) i j).ofLp ℓ)
      (hM : ∀ r ∈ Aᶜ, sg * (y t r).ofLp ℓ ≤ M_bd) (hBM : B ≤ M_bd) (hjY : jStar ∈ Ymm)
      (hjA : jStar ∈ Aᶜ) (hj_le : sg * (y t jStar).ofLp ℓ ≤ B) :
      sg * (y (t + 1) i).ofLp ℓ ≤ ω * B + (1 - ω) * M_bd + 0 := by
    obtain ⟨Vrem, hRem, hY_eq⟩ := isScalarMinMaxFilteredSet_iff.mp hY; rw [hy, add_zero]
    exact weighted_sum_signed_bound hFLoc hi .rfl hRem (hY_eq ▸ .rfl) hY.self_mem
      (fun r hr ↦ by rw [receivedVec_of_notMem hr]) hw sg hsg hM hBM hjY
      (by simpa only [receivedVec_of_notMem hjA] using hj_le)
  refine ⟨hω_pos, omega_le_one_of_isAuxTrajectory (Nat.zero_lt_of_lt ℓ.isLt) hR hAux,
    fun _ ↦ le_rfl, fun sg hsg t M_bd B hM hBM i hi hle ↦ ?_,
    signed_penetrate_of_robust hRob fun t sg hsg B M_sg J hJ hM hBM hreachJ ↦ ?_⟩
  · obtain ⟨Ymm, wy, hY, hw, hy⟩ := isAuxStep_iff.mp (hSteps t) i hi ℓ
    exact hstep sg hsg t M_bd B i i hi hY hw hy hM hBM hY.self_mem hi hle
  · obtain ⟨i, hiJ, hreach⟩ := isRReachable_iff.mp hreachJ; obtain ⟨hiA, hi_gt⟩ := (hJ i).mp hiJ
    obtain ⟨Ymm, wy, hY, hw, hy⟩ := isAuxStep_iff.mp (hSteps t) i hiA ℓ
    obtain ⟨Vrem, hRem, hY_eq⟩ := isScalarMinMaxFilteredSet_iff.mp hY
    obtain ⟨remKeep, remDrop, _, hDrop, hKeep, hVrem⟩ := isCoordMinMaxRemoved_signed hRem hsg
    obtain ⟨jStar, ⟨hj_in, hjA, hj_nJ⟩, hj_nD⟩ := exists_survivor_of_reachable hFLoc hiA
      (k := F) (by convert hreach using 2; omega) hDrop
    have hj_le := le_of_not_gt fun hgt ↦ hj_nJ ((hJ jStar).mpr ⟨hjA, hgt⟩)
    have hj_nK : jStar ∉ remKeep := fun hK ↦ by
      have := hKeep jStar hK
      simp only [receivedVec_of_notMem hiA, receivedVec_of_notMem hjA] at this; linarith
    exact ⟨i, hiA, hi_gt, hstep sg hsg t M_sg B i jStar hiA hY hw hy hM hBM
      (hY_eq ▸ ⟨mem_inClosedNeighborhood_iff.mpr (Or.inr hj_in),
        fun h ↦ (hVrem ▸ h).elim hj_nK hj_nD⟩) hjA hj_le⟩

end ScalarContractionEngine

section AuxConvergence

variable {V : Type*} {d : ℕ}

/-- Common limit `y[∞]` of regular agents' auxiliary points (`0` if `Aᶜ = ∅`). -/
noncomputable def auxLimit (A : Set V)
    (y : ℕ → V → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  @dite _ Aᶜ.Nonempty (Classical.propDecidable Aᶜ.Nonempty)
    (fun hR ↦ limUnder atTop (fun k : ℕ ↦ y k hR.some)) (fun _ ↦ 0)

lemma auxLimit_def (A : Set V) (y : ℕ → V → EuclideanSpace ℝ (Fin d)) :
    auxLimit A y = @dite _ Aᶜ.Nonempty (Classical.propDecidable Aᶜ.Nonempty)
      (fun hR ↦ limUnder atTop (fun k : ℕ ↦ y k hR.some)) (fun _ ↦ 0) := by rfl

/-- Any limit of all regular auxiliary trajectories equals `auxLimit A y`. -/
theorem eq_auxLimit_of_tendsto {A : Set V} {y : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {yInf : EuclideanSpace ℝ (Fin d)} (hR : Aᶜ.Nonempty)
    (hTendsto : ∀ i ∈ Aᶜ, Tendsto (fun k : ℕ ↦ y k i) atTop (𝓝 yInf)) :
    yInf = auxLimit A y := by
  rw [auxLimit_def, dite_eq_left hR]; exact (hTendsto hR.some hR.some_mem).limUnder_eq.symm

/-- Initialization formula `β = γ⁻¹ ‖[max_{i ∈ ℛ} x̂_i^{(ℓ)} - min_{i ∈ ℛ} x̂_i^{(ℓ)}]_ℓ‖`
when `y_i[0] = x̂_i^*` on regular agents. -/
theorem auxPrefactor_eq_of_init {A : Set V} {y : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {xHat : V → EuclideanSpace ℝ (Fin d)} {ω : ℝ} (hy0 : ∀ i ∈ Aᶜ, y 0 i = xHat i) :
    auxPrefactor A y ω = (auxContraction A ω)⁻¹ * ‖WithLp.toLp 2 (fun ℓ : Fin d ↦
      sSup ((fun i : V ↦ (xHat i).ofLp ℓ) '' Aᶜ) -
        sInf ((fun i : V ↦ (xHat i).ofLp ℓ) '' Aᶜ))‖ := by
  rw [auxPrefactor_def, auxDiamVec_def]; congr 3; ext ℓ
  have himg : (fun i : V ↦ (y 0 i).ofLp ℓ) '' Aᶜ = (fun i : V ↦ (xHat i).ofLp ℓ) '' Aᶜ :=
    Set.image_congr fun i hi ↦ congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp ℓ) (hy0 i hi)
  simp only [auxDiamCoord_apply, auxMax_apply, auxMin_apply, himg]

/-- Difference-of-extrema prefactor identity `β = γ⁻¹ ‖x̄ - x̲‖` under `y_i[0] = x̂_i^*`. -/
theorem auxPrefactor_eq_norm_sub_of_init {A : Set V} {y : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {xHat : V → EuclideanSpace ℝ (Fin d)} {ω : ℝ} (hy0 : ∀ i ∈ Aᶜ, y 0 i = xHat i) :
    auxPrefactor A y ω = (auxContraction A ω)⁻¹ *
      ‖WithLp.toLp 2 (fun ℓ : Fin d ↦ sSup ((fun i : V ↦ (xHat i).ofLp ℓ) '' Aᶜ)) -
        WithLp.toLp 2 (fun ℓ : Fin d ↦ sInf ((fun i : V ↦ (xHat i).ofLp ℓ) '' Aᶜ))‖ := by
  rw [auxPrefactor_eq_of_init hy0]; rfl

private lemma pow_div_lt_inv_mul_exp {A : Set V} {ω : ℝ} (hcard : 2 ≤ Aᶜ.ncard)
    (hω0 : 0 < ω) (hω1 : ω ≤ 1) (k : ℕ) :
    (auxContraction A ω) ^ (k / (Aᶜ.ncard - 1)) <
      (auxContraction A ω)⁻¹ * Real.exp (-auxRate A ω * (k : ℝ)) := by
  set T : ℕ := Aᶜ.ncard - 1; have hT_pos : 0 < T := by omega
  have hT_real : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  obtain ⟨_, hγ_lt⟩ := auxContraction_mem_Ico (A := A) hω0 hω1
  have hγ_pos : 0 < auxContraction A ω := by linarith
  have hq_gt : (k : ℝ) / (T : ℝ) - 1 < ((k / T : ℕ) : ℝ) := by
    have := Nat.mod_lt k hT_pos; have := Nat.div_add_mod k T
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hT_real]; exact_mod_cast (by nlinarith : k < (k / T + 1) * T)
  rw [show (auxContraction A ω) ^ (k / T) = Real.exp (-((k / T : ℕ) : ℝ) *
      Real.log (1 / auxContraction A ω)) by
    rw [one_div, Real.log_inv, neg_mul, mul_neg, neg_neg, Real.exp_nat_mul, Real.exp_log hγ_pos],
    show (auxContraction A ω)⁻¹ * Real.exp (-auxRate A ω * (k : ℝ)) =
      Real.exp ((1 - (k : ℝ) / (T : ℝ)) * Real.log (1 / auxContraction A ω)) by
    rw [← Real.exp_log (inv_pos.mpr hγ_pos), ← Real.exp_add, auxRate_def, show (T : ℝ) =
      (Aᶜ.ncard : ℝ) - 1 by dsimp only [T]; rw [Nat.cast_sub (by omega), Nat.cast_one],
      ← one_div (auxContraction A ω)]
    congr 1; field_simp [hT_real.ne']; ring]
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (by linarith)
    (Real.log_pos (one_lt_one_div hγ_pos hγ_lt)))

/-- Exponential convergence of regular auxiliary points to a common limit `y[∞]` in each
hyper-rectangle `[m^{(ℓ)}[k], M^{(ℓ)}[k]]`, with `≤` unconditionally and `<` when `𝐃[0] ≠ 0`. -/
theorem aux_convergence [Fintype V] {G : Digraph V} {A : Set V} {F : ℕ} {ω : ℝ}
    {y : ℕ → V → EuclideanSpace ℝ (Fin d)} {yAdv : ℕ → V → V → EuclideanSpace ℝ (Fin d)}
    (hd : 0 < d) (hcard : 2 ≤ Fintype.card V) (hFpos : 0 < F) (hFLoc : IsFLocal G A F)
    (hRob : IsRRobust G (2 * F + 1)) (hR : Aᶜ.Nonempty) (hAux : IsAuxTrajectory G A F ω y yAdv) :
    0 < auxRate A ω ∧ ∃ yInf : EuclideanSpace ℝ (Fin d),
      (∀ (k : ℕ) (ℓ : Fin d), yInf.ofLp ℓ ∈ Set.Icc (auxMin A y k ℓ) (auxMax A y k ℓ)) ∧
      (∀ k : ℕ, ∀ i ∈ Aᶜ,
        ‖y k i - yInf‖ ≤ auxPrefactor A y ω * Real.exp (-auxRate A ω * (k : ℝ))) ∧
      (auxDiamVec A y 0 ≠ 0 → ∀ k : ℕ, ∀ i ∈ Aᶜ,
        ‖y k i - yInf‖ < auxPrefactor A y ω * Real.exp (-auxRate A ω * (k : ℝ))) ∧
      (∀ i ∈ Aᶜ, Tendsto (fun k : ℕ ↦ y k i) atTop (𝓝 yInf)) := by
  have hR_card := two_le_ncard_compl_of_isRRobust_isFLocal hcard hFpos hRob hFLoc hR
  have hω0 := (isAuxTrajectory_iff.mp hAux).1
  have hω1 := omega_le_one_of_isAuxTrajectory hd hR hAux
  have hα := auxRate_pos hR_card hω0 hω1
  have hγ_nn : 0 ≤ auxContraction A ω := by linarith [(auxContraction_mem_Ico (A := A) hω0 hω1).1]
  set T := Aᶜ.ncard - 1; let hSeq := signedMinMaxSeq_of_isAuxTrajectory hFLoc hRob hR hAux
  have hM_anti : ∀ ℓ, Antitone (fun k ↦ auxMax A y k ℓ) := fun ℓ ↦ antitone_nat_of_succ_le fun k ↦
    by simpa only [auxMax_apply, regSup, Finset.sum_range_one, add_zero] using
      (regBounds_add_of_signed hR (hSeq ℓ) k 1).1
  have hm_mono : ∀ ℓ, Monotone (fun k ↦ auxMin A y k ℓ) := fun ℓ ↦ monotone_nat_of_le_succ fun k ↦
    by simpa only [auxMin_apply, regInf, Finset.sum_range_one, sub_zero] using
      (regBounds_add_of_signed hR (hSeq ℓ) k 1).2
  have hm_le_M : ∀ k ℓ, auxMin A y k ℓ ≤ auxMax A y k ℓ := fun k ℓ ↦ by
    rw [auxMin_apply, auxMax_apply]; exact regInf_le_regSup hR
  have hD_iter : ∀ (q : ℕ) (ℓ : Fin d),
      auxDiamCoord A y (q * T) ℓ ≤ (auxContraction A ω) ^ q * auxDiamCoord A y 0 ℓ := fun q ↦ by
    induction q with
    | zero => intro ℓ; simp
    | succ q ih =>
      intro ℓ; have hT := diam_contraction_of_signed hR_card (hSeq ℓ) (q * T)
      simp only [Finset.sum_const_zero, mul_zero, add_zero, ← auxMax_apply, ← auxMin_apply,
        ← auxDiamCoord_apply, regSup, regInf] at hT
      have := mul_le_mul_of_nonneg_left (ih ℓ) hγ_nn; rw [← mul_assoc, ← pow_succ'] at this
      rw [Nat.succ_mul]; exact hT.trans this
  let yInf : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun ℓ ↦ ⨆ k : ℕ, auxMin A y k ℓ)
  have hyInf_mem : ∀ k ℓ, yInf.ofLp ℓ ∈ Set.Icc (auxMin A y k ℓ) (auxMax A y k ℓ) := fun k ℓ ↦
    ⟨le_ciSup ⟨auxMax A y 0 ℓ, by
        rintro _ ⟨n, rfl⟩; exact (hm_le_M n ℓ).trans (hM_anti ℓ (Nat.zero_le n))⟩ k,
     ciSup_le fun n ↦ (hm_mono ℓ (le_max_left n k)).trans
       ((hm_le_M (max n k) ℓ).trans (hM_anti ℓ (le_max_right n k)))⟩
  have hnorm_pow : ∀ k, ∀ i ∈ Aᶜ,
      ‖y k i - yInf‖ ≤ (auxContraction A ω) ^ (k / T) * ‖auxDiamVec A y 0‖ := fun k i hi ↦ by
    have hpow := pow_nonneg hγ_nn (k / T)
    refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg hpow (norm_nonneg _))).2
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    have habs : |(y k i - yInf).ofLp ℓ| ≤ auxDiamCoord A y k ℓ := by
      have hm : auxMin A y k ℓ ≤ (y k i).ofLp ℓ := by
        rw [auxMin_apply]; exact regInf_le (u := fun r ↦ (y k r).ofLp ℓ) hi
      have hM : (y k i).ofLp ℓ ≤ auxMax A y k ℓ := by
        rw [auxMax_apply]; exact le_regSup (u := fun r ↦ (y k r).ofLp ℓ) hi
      rw [auxDiamCoord_apply, WithLp.ofLp_sub, Pi.sub_apply, abs_le]
      exact ⟨by linarith [hm, (hyInf_mem k ℓ).2], by linarith [hM, (hyInf_mem k ℓ).1]⟩
    have hD_bd : auxDiamCoord A y k ℓ ≤ (auxContraction A ω) ^ (k / T) * auxDiamCoord A y 0 ℓ :=
      (by simp only [auxDiamCoord_apply]; linarith [hM_anti ℓ (Nat.div_mul_le_self k T),
        hm_mono ℓ (Nat.div_mul_le_self k T)] :
        auxDiamCoord A y k ℓ ≤ auxDiamCoord A y ((k / T) * T) ℓ).trans (hD_iter (k / T) ℓ)
    have hD0 : 0 ≤ auxDiamCoord A y 0 ℓ := by
      rw [auxDiamCoord_apply]; exact sub_nonneg.mpr (hm_le_M 0 ℓ)
    simpa only [Real.norm_eq_abs, sq_abs, auxDiamVec_ofLp, mul_pow] using
      sq_le_sq' (by linarith [abs_nonneg ((y k i - yInf).ofLp ℓ), mul_nonneg hpow hD0])
        (habs.trans hD_bd)
  have hle : ∀ k, ∀ i ∈ Aᶜ,
      ‖y k i - yInf‖ ≤ auxPrefactor A y ω * Real.exp (-auxRate A ω * (k : ℝ)) := fun k i hi ↦
    (hnorm_pow k i hi).trans ((mul_le_mul_of_nonneg_right (pow_div_lt_inv_mul_exp hR_card hω0 hω1
      k).le (norm_nonneg _)).trans_eq (by rw [auxPrefactor_def]; ring))
  refine ⟨hα, yInf, hyInf_mem, hle, fun hne k i hi ↦ (hnorm_pow k i hi).trans_lt
    ((mul_lt_mul_of_pos_right (pow_div_lt_inv_mul_exp hR_card hω0 hω1 k) (norm_pos_iff.mpr
      hne)).trans_eq (by rw [auxPrefactor_def]; ring)), fun i hi ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hexp : Tendsto (fun k : ℕ ↦ Real.exp (-auxRate A ω * (k : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using tendsto_const_nhds.mul hexp)
    (fun _ ↦ norm_nonneg _) (fun k ↦ hle k i hi)

/-- Direct specification of `auxLimit A y`: rate positivity, hyper-rectangle invariance,
exponential bounds (`≤`, and `<` when `𝐃[0] ≠ 0`), and convergence of all regular agents. -/
theorem auxLimit_spec [Fintype V] {G : Digraph V} {A : Set V} {F : ℕ} {ω : ℝ}
    {y : ℕ → V → EuclideanSpace ℝ (Fin d)} {yAdv : ℕ → V → V → EuclideanSpace ℝ (Fin d)}
    (hd : 0 < d) (hcard : 2 ≤ Fintype.card V) (hFpos : 0 < F) (hFLoc : IsFLocal G A F)
    (hRob : IsRRobust G (2 * F + 1)) (hR : Aᶜ.Nonempty) (hAux : IsAuxTrajectory G A F ω y yAdv) :
    0 < auxRate A ω ∧
      (∀ (k : ℕ) (ℓ : Fin d),
        (auxLimit A y).ofLp ℓ ∈ Set.Icc (auxMin A y k ℓ) (auxMax A y k ℓ)) ∧
      (∀ k : ℕ, ∀ i ∈ Aᶜ,
        ‖y k i - auxLimit A y‖ ≤ auxPrefactor A y ω * Real.exp (-auxRate A ω * (k : ℝ))) ∧
      (auxDiamVec A y 0 ≠ 0 → ∀ k : ℕ, ∀ i ∈ Aᶜ,
        ‖y k i - auxLimit A y‖ < auxPrefactor A y ω * Real.exp (-auxRate A ω * (k : ℝ))) ∧
      (∀ i ∈ Aᶜ, Tendsto (fun k : ℕ ↦ y k i) atTop (𝓝 (auxLimit A y))) := by
  obtain ⟨hα, yInf, hIcc, hle, hlt, htend⟩ := aux_convergence hd hcard hFpos hFLoc hRob hR hAux
  have heq := eq_auxLimit_of_tendsto hR htend; subst heq; exact ⟨hα, hIcc, hle, hlt, htend⟩

/-- Genuine-carrier counterexample (`Fin 5`, `3`-robust loopless complete digraph, `F = 1`) where
all regular agents start at `0` (`𝐃[0] = 0`) and strict `<` fails (`0 < 0` is false). -/
theorem aux_convergence_strict_ineq_counterexample :
    let G : Digraph (Fin 5) := (Digraph.completeDigraph (Fin 5)).loopless
    let A : Set (Fin 5) := ∅; let y : ℕ → Fin 5 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let yAdv : ℕ → Fin 5 → Fin 5 → EuclideanSpace ℝ (Fin 1) := fun _ _ _ ↦ 0
    G.IsLoopless ∧ 0 < (1 : ℕ) ∧ 2 ≤ Fintype.card (Fin 5) ∧ IsFLocal G A 1 ∧
      IsRRobust G (2 * 1 + 1) ∧ Aᶜ.Nonempty ∧ IsAuxTrajectory G A 1 (1 / 5 : ℝ) y yAdv ∧
      ∀ yInf : EuclideanSpace ℝ (Fin 1),
        (∀ (k : ℕ) (ℓ : Fin 1), yInf.ofLp ℓ ∈ Set.Icc (auxMin A y k ℓ) (auxMax A y k ℓ)) →
          ¬ (‖y 0 0 - yInf‖ <
            auxPrefactor A y (1 / 5 : ℝ) * Real.exp (-auxRate A (1 / 5 : ℝ) * 0)) := by
  dsimp only; set G : Digraph (Fin 5) := (Digraph.completeDigraph (Fin 5)).loopless
  set A : Set (Fin 5) := ∅; set y : ℕ → Fin 5 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  have hcard : 2 ≤ Fintype.card (Fin 5) := by decide
  have hAux : IsAuxTrajectory G A 1 (1 / 5 : ℝ) y (fun _ _ _ ↦ 0) := by
    refine isAuxTrajectory_iff.mpr ⟨by norm_num, fun _ ↦ isAuxStep_iff.mpr fun i _ _ ↦ ?_⟩
    have hnb : inClosedNeighborhood G i = Set.univ := Set.eq_univ_of_forall fun j ↦
      mem_inClosedNeighborhood_iff.mpr <| (eq_or_ne j i).imp_right fun h ↦ by
        simp [G, Digraph.loopless_adj, Digraph.completeDigraph_eq_top, h]
    exact ⟨inClosedNeighborhood G i, fun _ ↦ (1 / 5 : ℝ),
      isScalarMinMaxFilteredSet_iff.mpr ⟨∅, isCoordMinMaxRemoved_iff.mpr ⟨∅, ∅,
        isUpperTrim_iff.mpr ⟨Set.empty_subset _, by simp, fun _ _ hq ↦ absurd hq.2 (by
          simp [A, y]), fun _ h ↦ h.elim⟩,
        isLowerTrim_iff.mpr ⟨Set.empty_subset _, by simp, fun _ _ hq ↦ absurd hq.2 (by
          simp [A, y]), fun _ h ↦ h.elim⟩, by simp⟩, by simp⟩,
      hnb ▸ isSupportedWeight_iff.mpr ⟨fun _ ↦ by norm_num, fun _ ↦ by simp,
        by norm_num [Finset.sum_const], fun _ _ ↦ le_rfl⟩, by simp [A, y]⟩
  refine ⟨Digraph.isLoopless_loopless _, Nat.zero_lt_one, hcard, isFLocal_iff.mpr fun _ _ ↦
    by simp [A], (loopless_completeDigraph_df_tolerance_iff (V := Fin 5) hcard).mpr (by decide),
    ⟨0, by simp [A]⟩, hAux, fun yInf hyInf ↦ ?_⟩
  have himg0 : (fun i : Fin 5 ↦ (y 0 i).ofLp 0) '' Aᶜ = {0} := by ext r; simp [A, y]
  have hyInf0 : yInf = 0 := by
    ext ℓ; fin_cases ℓ; have hmem := hyInf 0 0
    simp only [auxMin_apply, auxMax_apply, himg0, csInf_singleton, csSup_singleton,
      Set.mem_Icc] at hmem; change yInf.ofLp 0 = 0; linarith [hmem.1, hmem.2]
  have hdiam0 : auxDiamVec A y 0 = 0 := by
    ext ℓ; fin_cases ℓ
    simp [auxDiamVec_ofLp, auxDiamCoord_apply, auxMax_apply, auxMin_apply, himg0]
  rw [hyInf0, auxPrefactor_def, hdiam0]; simp

end AuxConvergence

section StateConsensus

variable {V : Type*} [Fintype V] {d : ℕ}

private theorem signedMinMaxSeq_of_isDMMTrajectory {G : Digraph V} {A : Set V}
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {η : ℕ → ℝ} {F : ℕ} {ω L : ℝ}
    {x z g y : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {xAdv yAdv : ℕ → V → V → EuclideanSpace ℝ (Fin d)}
    (hGrad : HasBoundedSubgradients f L) (hFLoc : IsFLocal G A F)
    (hRob : IsRRobust G ((2 * d + 1) * F + 1)) (hR : Aᶜ.Nonempty)
    (hTraj : IsDMMTrajectory G A f η F ω x z g y xAdv yAdv) (ℓ : Fin d) :
    SignedMinMaxSeq A ω (fun t i ↦ (x t i).ofLp ℓ) (fun t ↦ |η t| * L) := by
  obtain ⟨hL_pos, hL_bound⟩ := hasBoundedSubgradients_iff.mp hGrad
  obtain ⟨hω_pos, hSteps⟩ := isDMMTrajectory_iff.mp hTraj
  have hstep (sg : ℝ) (hsg : sg = 1 ∨ sg = -1) (t : ℕ) (M_bd B : ℝ) (i jStar : V) (hi : i ∈ Aᶜ)
      {Vdist Vmm : Set V} {wx : V → ℝ}
      (hDist : IsDistFilteredSet G F (y t i) (receivedVec A (x t) (xAdv t) i) i Vdist)
      (hMm : IsVecMinMaxFilteredSet Vdist (receivedVec A (x t) (xAdv t) i) i F Vmm)
      (hw : IsSupportedWeight ω Vmm wx)
      (hzk : z t i = ∑ j : V, wx j • receivedVec A (x t) (xAdv t) i j)
      (hgi : g t i ∈ euclideanSubdiff (f i) (z t i)) (hxNext : x (t + 1) i = z t i - η t • g t i)
      (hM : ∀ r ∈ Aᶜ, sg * (x t r).ofLp ℓ ≤ M_bd) (hBM : B ≤ M_bd) (hjVmm : jStar ∈ Vmm)
      (hjA : jStar ∈ Aᶜ) (hj_le : sg * (x t jStar).ofLp ℓ ≤ B) :
      sg * (x (t + 1) i).ofLp ℓ ≤ ω * B + (1 - ω) * M_bd + |η t| * L := by
    obtain ⟨Vrem, hRem, hVmm_eq⟩ := isVecMinMaxFilteredSet_iff.mp hMm
    have hbd := weighted_sum_signed_bound hFLoc hi hDist.subset (hRem ℓ)
      (fun q hq ↦ by rw [hVmm_eq] at hq; exact ⟨hq.1, fun hℓ ↦ hq.2 (Set.mem_iUnion.mpr ⟨ℓ, hℓ⟩)⟩)
      (hMm.self_mem hDist.self_mem) (fun r hr ↦ by rw [receivedVec_of_notMem hr]) hw sg hsg hM hBM
      hjVmm (by simpa only [receivedVec_of_notMem hjA] using hj_le)
    have hsq : |(g t i).ofLp ℓ| ^ 2 ≤ ‖g t i‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simpa only [Real.norm_eq_abs, sq_abs] using
        Finset.single_le_sum (fun m _ ↦ sq_nonneg (‖(g t i).ofLp m‖)) (Finset.mem_univ ℓ)
    have : |η t * (g t i).ofLp ℓ| ≤ |η t| * L := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left
        (((abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2).trans (hL_bound i (z t i) (g t i) hgi))
        (abs_nonneg (η t))
    have := abs_le.mp this
    simp only [hxNext, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      hzk, WithLp.ofLp_sum, Finset.sum_apply]; rcases hsg with rfl | rfl <;> linarith
  refine ⟨hω_pos, omega_le_one_of_isDMMTrajectory hR hTraj, fun _ ↦ mul_nonneg (abs_nonneg _)
    hL_pos.le, fun sg hsg t M_bd B hM hBM i hi hle ↦ ?_, signed_penetrate_of_robust hRob fun t sg
      hsg B M_sg J hJ hM hBM hreachJ ↦ ?_⟩
  · obtain ⟨⟨Vdist, Vmm, wx, hDist, hMm, hw, hzk⟩, hgi, hxNext⟩ :=
      (isDMMStep_iff.mp (hSteps t)).2 i hi
    exact hstep sg hsg t M_bd B i i hi hDist hMm hw hzk hgi hxNext hM hBM
      (hMm.self_mem hDist.self_mem) hi hle
  · classical
    have hd_pos : 0 < d := Nat.zero_lt_of_lt ℓ.isLt
    obtain ⟨i, hiJ, hreach⟩ := isRReachable_iff.mp hreachJ; obtain ⟨hiA, hi_gt⟩ := (hJ i).mp hiJ
    obtain ⟨⟨Vdist, Vmm, wx, hDist, hMm, hw, hzk⟩, hgi, hxNext⟩ :=
      (isDMMStep_iff.mp (hSteps t)).2 i hiA
    obtain ⟨remDist, hTrimDist, hVdist⟩ := isDistFilteredSet_iff.mp hDist
    obtain ⟨Vrem, hRem, hVmm⟩ := isVecMinMaxFilteredSet_iff.mp hMm
    obtain ⟨remKeep, remDrop, _, hDrop, hKeep, hVrem_ℓ⟩ := isCoordMinMaxRemoved_signed (hRem ℓ) hsg
    let Bad : Set V := remDist ∪ remDrop ∪ ⋃ m ∈ Finset.univ.erase ℓ, Vrem m
    let fSet : Fin d → Finset V := fun m ↦ (Set.toFinite (Vrem m)).toFinset
    have hother : (⋃ m ∈ Finset.univ.erase ℓ, Vrem m).ncard ≤ (d - 1) * (2 * F) := by
      rw [show (⋃ m ∈ Finset.univ.erase ℓ, Vrem m) = (↑((Finset.univ.erase ℓ).biUnion fSet) : Set V)
        by ext v; simp [fSet], Set.ncard_coe_finset]
      refine Finset.card_biUnion_le.trans
        ((Finset.sum_le_sum (g := fun _ ↦ 2 * F) fun m _ ↦ ?_).trans_eq ?_)
      · obtain ⟨rHi, rLo, hHi, hLo, hVm⟩ := isCoordMinMaxRemoved_iff.mp (hRem m)
        have := (isUpperTrim_iff.mp hHi).2.1; have := (isLowerTrim_iff.mp hLo).2.1
        have := Set.ncard_union_le rHi rLo
        have hc : (fSet m).card = (Vrem m).ncard := by rw [← Set.ncard_coe_finset]; simp [fSet]
        rw [hc, hVm]; omega
      · rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ ℓ), Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
    have hBad : Bad.ncard ≤ 2 * d * F := by
      have := Set.ncard_union_le (remDist ∪ remDrop) (⋃ m ∈ Finset.univ.erase ℓ, Vrem m)
      have := Set.ncard_union_le remDist remDrop; have := (isUpperTrim_iff.mp hTrimDist).2.1
      have : F + F + (d - 1) * (2 * F) = 2 * d * F := by
        rw [show F + F = 1 * (2 * F) by omega, ← add_mul, show 1 + (d - 1) = d by omega]; ring
      change (remDist ∪ remDrop ∪ ⋃ m ∈ Finset.univ.erase ℓ, Vrem m).ncard ≤ 2 * d * F; omega
    obtain ⟨jStar, ⟨hj_in, hjA, hj_nJ⟩, hj_nBad⟩ := exists_survivor_of_reachable hFLoc hiA
      (k := 2 * d * F) (by convert hreach using 2; ring) hBad
    have hj_le := le_of_not_gt fun hgt ↦ hj_nJ ((hJ jStar).mpr ⟨hjA, hgt⟩)
    have hj_nK : jStar ∉ remKeep := fun hK ↦ by
      have := hKeep jStar hK
      simp only [receivedVec_of_notMem hiA, receivedVec_of_notMem hjA] at this; linarith
    have hj_Vmm : jStar ∈ Vmm := by
      rw [hVmm, hVdist]
      refine ⟨⟨mem_inClosedNeighborhood_iff.mpr (Or.inr hj_in), fun h ↦ hj_nBad (.inl (.inl h))⟩,
        ?_⟩
      simp only [Set.mem_iUnion, not_exists]; intro m; rcases eq_or_ne m ℓ with rfl | hm
      · exact fun h ↦ (hVrem_ℓ ▸ h).elim hj_nK fun h2 ↦ hj_nBad (Or.inl (Or.inr h2))
      · exact fun h ↦ hj_nBad (.inr (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩)
          h))
    exact ⟨i, hiA, hi_gt, hstep sg hsg t M_sg B i jStar hiA hDist hMm hw hzk hgi hxNext
      hM hBM hj_Vmm hjA hj_le⟩

private lemma tendsto_zero_of_contraction_add {a b : ℕ → ℝ} {γ : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hstep : ∀ n, a (n + 1) ≤ γ * a n + b n) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hb) ((1 - γ) * (δ / 2))
    (mul_pos (sub_pos.mpr hγ1) (half_pos hδ))
  have hb_le : ∀ n ≥ N₁, b n ≤ (1 - γ) * (δ / 2) := fun n hn ↦ by
    have hd := hN₁ n hn; rw [Real.dist_eq, sub_zero] at hd; exact (le_abs_self (b n)).trans hd.le
  have hind : ∀ m : ℕ, a (N₁ + m) ≤ γ ^ m * a N₁ + δ / 2 := fun m ↦ by
    induction m with
    | zero => simp only [Nat.add_zero, pow_zero, one_mul]; linarith
    | succ m ih =>
      have := hstep (N₁ + m); have := mul_le_mul_of_nonneg_left ih hγ0
      have := hb_le (N₁ + m) (Nat.le_add_right N₁ m)
      rw [show N₁ + (m + 1) = N₁ + m + 1 by omega, pow_succ']; linarith
  obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp (by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).mul_const (a N₁)))
    (δ / 2) (half_pos hδ)
  refine ⟨N₁ + M₁, fun n hn ↦ ?_⟩
  obtain ⟨m, hm, rfl⟩ : ∃ m ≥ M₁, n = N₁ + m := ⟨n - N₁, by omega, by omega⟩
  have hm_lt := hM₁ m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hγ0 m) (ha N₁))] at hm_lt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha (N₁ + m))]; linarith [hind m]

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ ∑ i ∈ s, f i k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha, zero_add] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Asymptotic state consensus under DMM filtering: when subgradients are bounded, step sizes are
harmonic, the adversary set is `F`-local, and the graph is `((2d + 1)F + 1)`-robust, all regular
agents converge to consensus (`lim_{k → ∞} ‖x_i[k] - x_j[k]‖ = 0`). -/
theorem dmm_consensus {G : Digraph V} {A : Set V}
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {η : ℕ → ℝ} {F : ℕ} {ω L : ℝ}
    {x z g y : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {xAdv yAdv : ℕ → V → V → EuclideanSpace ℝ (Fin d)}
    (hGrad : HasBoundedSubgradients f L) (hStep : IsHarmonicStepSize η)
    (hFLoc : IsFLocal G A F) (hRob : IsRRobust G ((2 * d + 1) * F + 1))
    (hTraj : IsDMMTrajectory G A f η F ω x z g y xAdv yAdv) :
    ∀ i ∈ Aᶜ, ∀ j ∈ Aᶜ, Tendsto (fun k : ℕ ↦ ‖x k i - x k j‖) atTop (𝓝 0) := by
  intro i hi j hj
  by_cases hcard : 2 ≤ Aᶜ.ncard
  · have hR : Aᶜ.Nonempty := ⟨i, hi⟩
    have hγ := auxContraction_mem_Ico (A := A) (isDMMTrajectory_iff.mp hTraj).1
      (omega_le_one_of_isDMMTrajectory hR hTraj)
    set T := Aᶜ.ncard - 1; have hT_pos : 0 < T := by omega
    let ε : ℕ → ℝ := fun t ↦ |η t| * L
    have hε0 : Tendsto ε atTop (𝓝 0) := by
      simpa only [abs_zero, zero_mul] using hStep.tendsto_zero.abs.mul_const L
    have hwin0 : Tendsto (fun k : ℕ ↦ 2 * ∑ s ∈ Finset.range T, ε (k + s)) atTop (𝓝 0) := by
      have hsum : Tendsto (fun k : ℕ ↦ ∑ s ∈ Finset.range T, ε (k + s)) atTop (𝓝 0) :=
        tendsto_finset_sum_zero (Finset.range T) fun s _ ↦ hε0.comp (tendsto_add_atTop_nat s)
      simpa only [mul_zero] using tendsto_const_nhds.mul hsum
    have hmul_top : Tendsto (fun q : ℕ ↦ q * T) atTop atTop :=
      tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun q hq ↦ hq.trans (Nat.le_mul_of_pos_right q hT_pos)⟩
    have hdiv_top : Tendsto (fun k : ℕ ↦ k / T) atTop atTop :=
      tendsto_atTop_atTop.mpr fun B ↦ ⟨B * T, fun k hk ↦ (Nat.le_div_iff_mul_le hT_pos).mpr hk⟩
    have hcoord_sq : ∀ ℓ : Fin d,
        Tendsto (fun k : ℕ ↦ ‖(x k i - x k j).ofLp ℓ‖ ^ 2) atTop (𝓝 0) := fun ℓ ↦ by
      have hSeq := signedMinMaxSeq_of_isDMMTrajectory hGrad hFLoc hRob hR hTraj ℓ
      let D : ℕ → ℝ := fun k ↦
        regSup A (fun r ↦ (x k r).ofLp ℓ) - regInf A (fun r ↦ (x k r).ofLp ℓ)
      have hD_nn : ∀ k, 0 ≤ D k := fun k ↦ sub_nonneg.mpr (regInf_le_regSup hR)
      have hD_sub : Tendsto (fun q : ℕ ↦ D (q * T)) atTop (𝓝 0) :=
        tendsto_zero_of_contraction_add (fun q ↦ hD_nn (q * T)) (by linarith [hγ.1]) hγ.2
          (fun q ↦ by
            simpa only [Nat.succ_mul, Function.comp_apply, show Aᶜ.ncard - 1 = T from rfl] using
              diam_contraction_of_signed hcard hSeq (q * T)) (hwin0.comp hmul_top)
      have hD0 : Tendsto D atTop (𝓝 0) := by
        have hup : ∀ k : ℕ,
            D k ≤ D ((k / T) * T) + 2 * ∑ s ∈ Finset.range T, ε ((k / T) * T + s) := fun k ↦ by
          have hbd := regBounds_add_of_signed hR hSeq ((k / T) * T) (k % T)
          rw [show (k / T) * T + k % T = k by simpa only [mul_comm] using Nat.div_add_mod k T]
            at hbd
          have hsum_le : ∑ s ∈ Finset.range (k % T), ε ((k / T) * T + s) ≤
              ∑ s ∈ Finset.range T, ε ((k / T) * T + s) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (Nat.mod_lt k hT_pos).le) fun s _ _ ↦ hSeq.eps_nonneg _
          dsimp only [D]; linarith [hbd.1, hbd.2, hsum_le]
        have hrhs := (hD_sub.comp hdiv_top).add ((hwin0.comp hmul_top).comp hdiv_top)
        rw [add_zero] at hrhs
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs hD_nn hup
      have hdiff0 : Tendsto (fun k : ℕ ↦ ‖(x k i - x k j).ofLp ℓ‖) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hD0
          (fun _ ↦ norm_nonneg _) fun k ↦ by
            rw [Real.norm_eq_abs, WithLp.ofLp_sub, Pi.sub_apply, abs_le]
            have := regInf_le (u := fun r ↦ (x k r).ofLp ℓ) hi
            have := le_regSup (u := fun r ↦ (x k r).ofLp ℓ) hi
            have := regInf_le (u := fun r ↦ (x k r).ofLp ℓ) hj
            have := le_regSup (u := fun r ↦ (x k r).ofLp ℓ) hj
            dsimp only [D]; exact ⟨by linarith, by linarith⟩
      simpa only [zero_pow (by decide : 2 ≠ 0)] using hdiff0.pow 2
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp
      ((tendsto_finset_sum_zero Finset.univ fun ℓ _ ↦ hcoord_sq ℓ).congr fun k ↦
        (PiLp.norm_sq_eq_of_L2 _ (x k i - x k j)).symm)
    rw [Real.sqrt_zero] at hsqrt; exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  · have hsub : Aᶜ.Subsingleton := (Set.ncard_le_one_iff_eq (Set.toFinite Aᶜ)).mp (by omega)
      |>.elim (· ▸ Set.subsingleton_empty) fun ⟨_, ha⟩ ↦ ha ▸ Set.subsingleton_singleton
    have : i = j := hsub hi hj; subst this; simp

end StateConsensus

end Papers.arxiv_2403_06502
