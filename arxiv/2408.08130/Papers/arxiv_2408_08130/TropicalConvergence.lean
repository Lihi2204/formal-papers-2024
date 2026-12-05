module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Briec, Stéphane Mussard, Paola
   Ravelojaona, "Kolm-Pollack Form, Translation Homotheticity and Tropical Limit of Production
   Technologies", arXiv:2408.08130, https://arxiv.org/abs/2408.08130. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08130.TropicalProduction

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Painlevé–Kuratowski Convergence of Quantized to Tropical Production Technologies

Formalization of the Painlevé–Kuratowski set-convergence results in Section 5.1 of Walter Briec,
Stéphane Mussard, and Paola Ravelojaona, *Kolm-Pollack Form, Translation Homotheticity and
Tropical Limit of Production Technologies* (`arXiv:2408.08130`, CC BY 4.0), in Lean under standard
Lean axioms.

## Main declarations

- `isKuratowskiLimit_homogHull`, `isKuratowskiLimit_nonnegHomogHull`,
  `isKuratowskiLimit_posHomogHull`, `isKuratowskiLimit_transHomogHull`: Painlevé–Kuratowski
  limits of homogeneous, nonnegative/positive homogeneous, and translation-homothetic spans under
  uniform boundedness (and origin avoidance for multiplicative spans).
- `isKuratowskiLimit_add_freeDisposalCone_inter`: Painlevé–Kuratowski convergence of
  $(C_n + K) \cap \mathbb{R}_+^{m+n}$ under uniform boundedness and
  $C_n \subseteq \mathbb{R}_+^{m+n}$.
- `isKuratowskiLimit_quantizedVRSTech_atTop`, `isKuratowskiLimit_quantizedVRSTech_atBot`,
  `isKuratowskiLimit_quantizedCRSTech_atTop`, `isKuratowskiLimit_quantizedCRSTech_atBot`:
  Painlevé–Kuratowski convergence of $T_{\mathbb{Q}_{\alpha_r}, V}(A)$ (for nonnegative data)
  and $T_{\mathbb{Q}_{\alpha_r}, C}(A)$ (for arbitrary finite data) to the Max-Plus and Min-Plus
  limit technologies as $\alpha_r \to +\infty$ and $\alpha_r \to -\infty$.

## Source correspondence

- §5.1 (Kuratowski span limit proposition): `isKuratowskiLimit_homogHull`,
  `isKuratowskiLimit_nonnegHomogHull`, `isKuratowskiLimit_posHomogHull`,
  `isKuratowskiLimit_transHomogHull`.
- §5.1 (Kuratowski free-disposal cone intersection proposition):
  `isKuratowskiLimit_add_freeDisposalCone_inter`.
- §5.1 (quantized-to-tropical VRS/CRS convergence proposition):
  `isKuratowskiLimit_quantizedVRSTech_atTop`, `isKuratowskiLimit_quantizedVRSTech_atBot`,
  `isKuratowskiLimit_quantizedCRSTech_atTop`, `isKuratowskiLimit_quantizedCRSTech_atBot`.

## Formalization notes

- §5.1 assumes only compactness of individual terms $C_n$ in the Kuratowski limit propositions
  for $Hh(C_n)$ and $(C_n + K) \cap \mathbb{R}_+^d$; uniform boundedness of $\bigcup_n C_n$
  (and $0 \notin C$ for $Hh$) is needed to prevent escaping/shrinking sequences from creating
  spurious limit rays or disposable boundary points.
- §5.1 states VRS convergence $T_{\mathbb{Q}_{\alpha_k}, V}(A) \to T_{\mathbb{Q}_{\pm\infty}, V}(A)$
  for arbitrary finite $A \subset \mathbb{R}^d$; this requires $A \subset \mathbb{R}_+^d$
  (counterexamples exist when negative output coordinates are allowed). By contrast, CRS
  convergence $T_{\mathbb{Q}_{\alpha_k}, C}(A) \to T_{\mathbb{Q}_{\pm\infty}, C}(A)$ holds for
  all $A \subset \mathbb{R}^d$.
-/

@[expose] public section

open Filter Set Topology
open scoped Pointwise

namespace Papers.arxiv_2408_08130

private lemma mem_sigmaProdConvexHull_local {l m n : ℕ} {α : ℝ}
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} {p : (Fin m → ℝ) × (Fin n → ℝ)} :
    p ∈ sigmaProdConvexHull α A ↔ ∃ s : Fin l → ℝ, (∀ k, 0 ≤ s k) ∧ (∑ k, s k = 1) ∧
      (∀ i, p.1 i = (1 / α) * Real.log (∑ k, s k * Real.exp (α * (A k).1 i))) ∧
      (∀ j, p.2 j = (1 / α) * Real.log (∑ k, s k * Real.exp (α * (A k).2 j))) := Iff.rfl

private lemma mem_tropCRSHullMax_local {l m n : ℕ} {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)}
    {p : (Fin m → ℝ) × (Fin n → ℝ)} :
    p ∈ tropCRSHullMax A ↔ ∃ t : Fin l → WithBot ℝ, (∃ k, t k ≠ ⊥) ∧
      (∀ i, (⨆ k, t k + ((A k).1 i : WithBot ℝ)) ≤ (p.1 i : WithBot ℝ)) ∧
      (∀ j, (p.2 j : WithBot ℝ) ≤ ⨆ k, t k + ((A k).2 j : WithBot ℝ)) := Iff.rfl

private lemma mem_tropCRSHullMin_local {l m n : ℕ} {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)}
    {p : (Fin m → ℝ) × (Fin n → ℝ)} :
    p ∈ tropCRSHullMin A ↔ ∃ t : Fin l → WithTop ℝ, (∃ k, t k ≠ ⊤) ∧
      (∀ i, (⨅ k, t k + ((A k).1 i : WithTop ℝ)) ≤ (p.1 i : WithTop ℝ)) ∧
      (∀ j, (p.2 j : WithTop ℝ) ≤ ⨅ k, t k + ((A k).2 j : WithTop ℝ)) := Iff.rfl

private lemma prodJoinHomeo_apply_local' (m n : ℕ) (p : (Fin m → ℝ) × (Fin n → ℝ)) :
    (prodJoinHomeo m n p : Fin (m + n) → ℝ) = Fin.append p.1 p.2 := rfl

private lemma coe_ciSup_fin_withBot_local {l : ℕ} (hl : 0 < l) (f : Fin l → ℝ) :
    ((⨆ k, f k : ℝ) : WithBot ℝ) = ⨆ k, (f k : WithBot ℝ) := by
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  obtain ⟨k₀, hk₀⟩ := exists_eq_ciSup_of_finite (f := f)
  let g : Fin l → WithBot ℝ := fun k ↦ (f k : WithBot ℝ)
  exact le_antisymm
    (by rw [← hk₀]; exact le_ciSup (Set.finite_range g).bddAbove k₀)
    (ciSup_le fun k ↦ WithBot.coe_le_coe.mpr (le_ciSup (Set.finite_range f).bddAbove k))

private lemma coe_ciInf_fin_withTop_local {l : ℕ} (hl : 0 < l) (f : Fin l → ℝ) :
    ((⨅ k, f k : ℝ) : WithTop ℝ) = ⨅ k, (f k : WithTop ℝ) := by
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  obtain ⟨k₀, hk₀⟩ := exists_eq_ciInf_of_finite (f := f)
  let g : Fin l → WithTop ℝ := fun k ↦ (f k : WithTop ℝ)
  exact le_antisymm
    (le_ciInf fun k ↦ WithTop.coe_le_coe.mpr (ciInf_le (Set.finite_range f).bddBelow k))
    (by rw [← hk₀]; exact ciInf_le (Set.finite_range g).bddBelow k₀)

private lemma mem_tropCRSHullMax_iff_real_local {l m n : ℕ} (hl : 0 < l) (hm : 1 ≤ m)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (p : (Fin m → ℝ) × (Fin n → ℝ)) :
    p ∈ tropCRSHullMax A ↔
      ∀ j : Fin n, p.2 j ≤ ⨆ k : Fin l, (⨅ i : Fin m, p.1 i - (A k).1 i) + (A k).2 j := by
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  rw [mem_tropCRSHullMax_local]; constructor
  · rintro ⟨t, _, hle, hge⟩ j
    have htk_le : ∀ k, t k ≤ ((⨅ i : Fin m, p.1 i - (A k).1 i : ℝ) : WithBot ℝ) := fun k ↦ by
      cases hk : t k using WithBot.recBotCoe with
      | bot => exact bot_le
      | coe r =>
        rw [WithBot.coe_le_coe]; refine le_ciInf fun i ↦ ?_
        have hi := (le_ciSup (Set.finite_range fun k' ↦ t k' + ((A k').1 i : WithBot ℝ)).bddAbove
          k).trans (hle i)
        rw [hk, ← WithBot.coe_add, WithBot.coe_le_coe] at hi; linarith
    have hgj : (p.2 j : WithBot ℝ) ≤
        ((⨆ k : Fin l, (⨅ i : Fin m, p.1 i - (A k).1 i) + (A k).2 j : ℝ) : WithBot ℝ) := by
      rw [coe_ciSup_fin_withBot_local hl]
      refine (hge j).trans (ciSup_le fun k ↦ (add_le_add_left (htk_le k) _).trans ?_)
      rw [← WithBot.coe_add]
      exact le_ciSup (Set.finite_range fun k' : Fin l ↦
        (((⨅ i : Fin m, p.1 i - (A k').1 i) + (A k').2 j : ℝ) : WithBot ℝ)).bddAbove k
    exact WithBot.coe_le_coe.mp hgj
  · intro hge
    let t : Fin l → WithBot ℝ := fun k ↦ ((⨅ i : Fin m, p.1 i - (A k).1 i : ℝ) : WithBot ℝ)
    refine ⟨t, ⟨⟨0, hl⟩, WithBot.coe_ne_bot⟩, fun i ↦ ciSup_le fun k ↦ ?_, fun j ↦ ?_⟩
    · rw [← WithBot.coe_add, WithBot.coe_le_coe]
      linarith [ciInf_le (Set.finite_range fun i' : Fin m ↦ p.1 i' - (A k).1 i').bddBelow i]
    · simp_rw [t, ← WithBot.coe_add, ← coe_ciSup_fin_withBot_local hl, WithBot.coe_le_coe]
      exact hge j

private lemma mem_tropCRSHullMin_iff_real_local {l m n : ℕ} (hl : 0 < l) (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (p : (Fin m → ℝ) × (Fin n → ℝ)) :
    p ∈ tropCRSHullMin A ↔
      ∀ i : Fin m, (⨅ k : Fin l, (⨆ j : Fin n, p.2 j - (A k).2 j) + (A k).1 i) ≤ p.1 i := by
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [mem_tropCRSHullMin_local]; constructor
  · rintro ⟨t, _, hle, hge⟩ i
    have htk_ge : ∀ k, ((⨆ j : Fin n, p.2 j - (A k).2 j : ℝ) : WithTop ℝ) ≤ t k := fun k ↦ by
      cases hk : t k using WithTop.recTopCoe with
      | top => exact le_top
      | coe r =>
        rw [WithTop.coe_le_coe]; refine ciSup_le fun j ↦ ?_
        have hj := (hge j).trans (ciInf_le
          (Set.finite_range fun k' ↦ t k' + ((A k').2 j : WithTop ℝ)).bddBelow k)
        rw [hk, ← WithTop.coe_add, WithTop.coe_le_coe] at hj; linarith
    have hgi : ((⨅ k : Fin l, (⨆ j : Fin n, p.2 j - (A k).2 j) + (A k).1 i : ℝ) : WithTop ℝ) ≤
        (p.1 i : WithTop ℝ) := by
      rw [coe_ciInf_fin_withTop_local hl]
      refine (le_ciInf fun k ↦ ?_).trans (hle i)
      refine le_trans ?_ (add_le_add_left (htk_ge k) _)
      rw [← WithTop.coe_add]
      exact ciInf_le (Set.finite_range fun k' : Fin l ↦
        (((⨆ j : Fin n, p.2 j - (A k').2 j) + (A k').1 i : ℝ) : WithTop ℝ)).bddBelow k
    exact WithTop.coe_le_coe.mp hgi
  · intro hle
    let t : Fin l → WithTop ℝ := fun k ↦ ((⨆ j : Fin n, p.2 j - (A k).2 j : ℝ) : WithTop ℝ)
    refine ⟨t, ⟨⟨0, hl⟩, WithTop.coe_ne_top⟩, fun i ↦ ?_, fun j ↦ le_ciInf fun k ↦ ?_⟩
    · simp_rw [t, ← WithTop.coe_add, ← coe_ciInf_fin_withTop_local hl, WithTop.coe_le_coe]
      exact hle i
    · rw [← WithTop.coe_add, WithTop.coe_le_coe]
      linarith [le_ciSup (Set.finite_range fun j' : Fin n ↦ p.2 j' - (A k).2 j').bddAbove j]

private lemma continuous_iSup_fin_succ_local :
    ∀ {d : ℕ}, Continuous (fun f : Fin (d + 1) → ℝ ↦ ⨆ k, f k)
  | 0 => by simpa [ciSup_unique] using continuous_apply 0
  | d + 1 => by
    have hrew : (fun f : Fin (d + 2) → ℝ ↦ ⨆ k, f k) =
        fun f ↦ max (f 0) (⨆ k : Fin (d + 1), f k.succ) := funext fun f ↦ le_antisymm
      (ciSup_le (Fin.cases (le_max_left _ _) fun k ↦ (le_ciSup
        (Set.finite_range fun j : Fin (d + 1) ↦ f j.succ).bddAbove k).trans (le_max_right _ _)))
      (max_le (le_ciSup (Set.finite_range f).bddAbove 0)
        (ciSup_le fun k ↦ le_ciSup (Set.finite_range f).bddAbove k.succ))
    rw [hrew]; exact (continuous_apply 0).max
      (continuous_iSup_fin_succ_local.comp (continuous_pi fun k ↦ continuous_apply k.succ))

private lemma continuous_iSup_pos_local {d : ℕ} (hd : 0 < d) :
    Continuous (fun f : Fin d → ℝ ↦ ⨆ k, f k) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'; exact continuous_iSup_fin_succ_local

private lemma continuous_iInf_pos_local {d : ℕ} (hd : 0 < d) :
    Continuous (fun f : Fin d → ℝ ↦ ⨅ k, f k) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hrew : (fun f : Fin d → ℝ ↦ ⨅ k, f k) = fun f ↦ -(⨆ k, -f k) := funext fun f ↦
    le_antisymm (le_neg.mp (ciSup_le fun k ↦ neg_le_neg (ciInf_le
      (Set.finite_range f).bddBelow k))) (le_ciInf fun k ↦ neg_le.mp (le_ciSup
      (Set.finite_range fun k' ↦ -f k').bddAbove k))
  rw [hrew]; exact ((continuous_iSup_pos_local hd).comp
    (continuous_pi fun k ↦ (continuous_apply k).neg)).neg

private lemma isKuratowskiLimit_preimage_homeo {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [FirstCountableTopology X] [FirstCountableTopology Y]
    (e : X ≃ₜ Y) {S : ℕ → Set Y} {L : Set Y} (hlim : IsKuratowskiLimit S L) :
    IsKuratowskiLimit (fun r ↦ e ⁻¹' S r) (e ⁻¹' L) := by
  rw [isKuratowskiLimit_iff_exists_tendsto_and_subseq] at hlim ⊢
  refine ⟨fun x hx ↦ ?_, fun x φ u hφ hu hmem ↦ ?_⟩
  · obtain ⟨v, hv_lim, hv_mem⟩ := hlim.1 (e x) hx
    refine ⟨fun r ↦ e.symm (v r), ?_, hv_mem.mono fun r hr ↦ by simpa using hr⟩
    have hlim' := e.symm.continuous.continuousAt.tendsto.comp hv_lim
    rw [e.symm_apply_apply] at hlim'; exact hlim'
  · exact hlim.2 (e x) φ (fun k ↦ e (u k)) hφ (e.continuous.continuousAt.tendsto.comp hu) hmem

private lemma isKuratowskiLimit_homog_aux {d : ℕ} {P : ℝ → Prop} (hP : IsClosed {r : ℝ | P r})
    {C : ℕ → Set (Fin d → ℝ)} {L : Set (Fin d → ℝ)} (hlim : IsKuratowskiLimit C L)
    (hbound : ∃ R : ℝ, ∀ n, ∀ v ∈ C n, ‖v‖ ≤ R) (h0 : (0 : Fin d → ℝ) ∉ L) :
    IsKuratowskiLimit (fun n ↦ {x | ∃ v ∈ C n, ∃ lam : ℝ, P lam ∧ x = lam • v})
      {x | ∃ v ∈ L, ∃ lam : ℝ, P lam ∧ x = lam • v} := by
  rw [isKuratowskiLimit_iff_exists_tendsto_and_subseq] at hlim ⊢
  obtain ⟨R, hR⟩ := hbound
  refine ⟨?_, ?_⟩
  · rintro _ ⟨v, hv, lam, hlam, rfl⟩
    obtain ⟨u, hu_lim, hu_mem⟩ := hlim.1 v hv
    exact ⟨fun n ↦ lam • u n, tendsto_const_nhds.smul hu_lim,
      hu_mem.mono fun n hn ↦ ⟨u n, hn, lam, hlam, rfl⟩⟩
  · intro x φ u hφ hu_lim hu_mem
    choose v hv lam hlam hu_eq using hu_mem
    have hcomp_v : IsCompact (Metric.closedBall (0 : Fin d → ℝ) R) := isCompact_closedBall 0 R
    obtain ⟨v₀, _, ψ, hψ, hv_lim⟩ := hcomp_v.tendsto_subseq fun k ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR (φ k) (v k) (hv k)
    have hv₀L : v₀ ∈ L := hlim.2 v₀ (φ ∘ ψ) (v ∘ ψ) (hφ.comp hψ) hv_lim (fun k ↦ hv (ψ k))
    have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr fun hv₀0 ↦ h0 (hv₀0 ▸ hv₀L)
    have hnorm_v : Tendsto (fun k ↦ ‖v (ψ k)‖) atTop (𝓝 ‖v₀‖) :=
      continuous_norm.continuousAt.tendsto.comp hv_lim
    have hnorm_u : Tendsto (fun k ↦ ‖u (ψ k)‖) atTop (𝓝 ‖x‖) :=
      continuous_norm.continuousAt.tendsto.comp (hu_lim.comp hψ.tendsto_atTop)
    have hlam_norm : Tendsto (fun k ↦ |lam (ψ k)|) atTop (𝓝 (‖x‖ / ‖v₀‖)) := by
      have hdiv := hnorm_u.div hnorm_v hv₀_pos.ne'
      refine hdiv.congr' ((hnorm_v.eventually (Ioi_mem_nhds (half_lt_self hv₀_pos))).mono
        fun k hk ↦ ?_)
      have hvk_pos : 0 < ‖v (ψ k)‖ := lt_trans (half_pos hv₀_pos) hk
      rw [Pi.div_apply, hu_eq (ψ k), norm_smul, Real.norm_eq_abs,
        mul_div_cancel_right₀ _ hvk_pos.ne']
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ᶠ k in atTop, lam (ψ k) ∈ Metric.closedBall (0 : ℝ) M := by
      refine ⟨‖x‖ / ‖v₀‖ + 1, (hlam_norm.eventually (Metric.ball_mem_nhds _ zero_lt_one)).mono
        fun k hk ↦ ?_⟩
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      have h2 := Metric.mem_ball.mp hk
      rw [Real.dist_eq] at h2
      have h3 := (le_abs_self (|lam (ψ k)| - ‖x‖ / ‖v₀‖)).trans h2.le
      linarith
    obtain ⟨K, hK⟩ := eventually_atTop.mp hM
    have hcomp_lam : IsCompact (Metric.closedBall (0 : ℝ) (max M 0)) := isCompact_closedBall 0 _
    obtain ⟨lam₀, _, η, hη, hlam_lim⟩ := hcomp_lam.tendsto_subseq fun k ↦ by
      have hk := hK (k + K) (Nat.le_add_left _ _)
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hk ⊢
      exact hk.trans (le_max_left _ _)
    have hlam₀_P : P lam₀ := hP.mem_of_tendsto hlam_lim (Eventually.of_forall fun k ↦ hlam _)
    have hx_lim : Tendsto (fun k ↦ u (ψ (η k + K))) atTop (𝓝 x) :=
      hu_lim.comp ((hψ.comp (hη.add_const K)).tendsto_atTop)
    have hsmul_lim : Tendsto (fun k ↦ lam (ψ (η k + K)) • v (ψ (η k + K))) atTop (𝓝 (lam₀ • v₀)) :=
      hlam_lim.smul (hv_lim.comp ((hη.add_const K).tendsto_atTop))
    have hsmul_eq : (fun k ↦ lam (ψ (η k + K)) • v (ψ (η k + K))) =
        fun k ↦ u (ψ (η k + K)) := funext fun k ↦ (hu_eq (ψ (η k + K))).symm
    rw [hsmul_eq] at hsmul_lim
    exact ⟨v₀, hv₀L, lam₀, hlam₀_P, tendsto_nhds_unique hx_lim hsmul_lim⟩

/-! ### Part 3: Kuratowski Convergence of Spans, Cones, and Quantized Technologies (§5.1) -/

section KuratowskiConvergence

/-- Painlevé–Kuratowski convergence of homogeneous spans $Hh(C_n) \to Hh(L)$ under uniform
boundedness of $\{C_n\}$ and $0 \notin L$. -/
theorem isKuratowskiLimit_homogHull {d : ℕ} {C : ℕ → Set (Fin d → ℝ)} {L : Set (Fin d → ℝ)}
    (hlim : IsKuratowskiLimit C L) (hbound : ∃ R : ℝ, ∀ n, ∀ v ∈ C n, ‖v‖ ≤ R)
    (h0 : (0 : Fin d → ℝ) ∉ L) :
    IsKuratowskiLimit (fun n ↦ homogHull (C n)) (homogHull L) := by
  have heqC : (fun n ↦ homogHull (C n)) =
      fun n ↦ {x | ∃ v ∈ C n, ∃ lam : ℝ, True ∧ x = lam • v} := by
    ext n x; simp [mem_homogHull_iff]
  have heqL : homogHull L = {x | ∃ v ∈ L, ∃ lam : ℝ, True ∧ x = lam • v} := by
    ext x; simp [mem_homogHull_iff]
  rw [heqC, heqL]
  exact isKuratowskiLimit_homog_aux isClosed_univ hlim hbound h0

/-- Painlevé–Kuratowski convergence of nonnegative homogeneous spans under uniform boundedness of
$\{C_n\}$ and $0 \notin L$. -/
theorem isKuratowskiLimit_nonnegHomogHull {d : ℕ} {C : ℕ → Set (Fin d → ℝ)} {L : Set (Fin d → ℝ)}
    (hlim : IsKuratowskiLimit C L) (hbound : ∃ R : ℝ, ∀ n, ∀ v ∈ C n, ‖v‖ ≤ R)
    (h0 : (0 : Fin d → ℝ) ∉ L) :
    IsKuratowskiLimit (fun n ↦ nonnegHomogHull (C n)) (nonnegHomogHull L) := by
  have heqC : (fun n ↦ nonnegHomogHull (C n)) =
      fun n ↦ {x | ∃ v ∈ C n, ∃ lam : ℝ, (0 ≤ lam) ∧ x = lam • v} := by
    ext n x; simp [mem_nonnegHomogHull_iff]
  have heqL : nonnegHomogHull L = {x | ∃ v ∈ L, ∃ lam : ℝ, (0 ≤ lam) ∧ x = lam • v} := by
    ext x; simp [mem_nonnegHomogHull_iff]
  rw [heqC, heqL]
  exact isKuratowskiLimit_homog_aux isClosed_Ici hlim hbound h0

/-- Painlevé–Kuratowski limit of positive homogeneous spans equals `nonnegHomogHull L` when $L$ is
nonempty, under uniform boundedness of $\{C_n\}$ and $0 \notin L$. -/
theorem isKuratowskiLimit_posHomogHull {d : ℕ} {C : ℕ → Set (Fin d → ℝ)} {L : Set (Fin d → ℝ)}
    (hlim : IsKuratowskiLimit C L) (hL : L.Nonempty)
    (hbound : ∃ R : ℝ, ∀ n, ∀ v ∈ C n, ‖v‖ ≤ R) (h0 : (0 : Fin d → ℝ) ∉ L) :
    IsKuratowskiLimit (fun n ↦ posHomogHull (C n)) (nonnegHomogHull L) := by
  have hnn := isKuratowskiLimit_nonnegHomogHull hlim hbound h0
  rw [isKuratowskiLimit_iff_exists_tendsto_and_subseq] at hlim hnn ⊢
  refine ⟨fun x hx ↦ ?_, fun x φ u hφ hu hmem ↦ hnn.2 x φ u hφ hu fun k ↦ ?_⟩
  · rw [mem_nonnegHomogHull_iff] at hx
    obtain ⟨v, hv, lam, hlam, rfl⟩ := hx
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · obtain ⟨w, hw⟩ := hL
      obtain ⟨u, hu_lim, hu_mem⟩ := hlim.1 w hw
      refine ⟨fun n ↦ ((1 : ℝ) / ((n : ℝ) + 1)) • u n, ?_, ?_⟩
      · have ht0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using ht0.smul hu_lim
      · exact hu_mem.mono fun n hn ↦
          mem_posHomogHull_iff.mpr ⟨u n, hn, 1 / ((n : ℝ) + 1), by positivity, rfl⟩
    · obtain ⟨u, hu_lim, hu_mem⟩ := hlim.1 v hv
      exact ⟨fun n ↦ lam • u n, tendsto_const_nhds.smul hu_lim,
        hu_mem.mono fun n hn ↦ mem_posHomogHull_iff.mpr ⟨u n, hn, lam, hlam_pos, rfl⟩⟩
  · obtain ⟨v, hv, lam, hlam, h⟩ := mem_posHomogHull_iff.mp (hmem k)
    exact mem_nonnegHomogHull_iff.mpr ⟨v, hv, lam, hlam.le, h⟩

/-- Painlevé–Kuratowski convergence of translation-homothetic spans $Th(C_n) \to Th(L)$ under
uniform boundedness of $\{C_n\}$. -/
theorem isKuratowskiLimit_transHomogHull {d : ℕ} {C : ℕ → Set (Fin d → ℝ)} {L : Set (Fin d → ℝ)}
    (hlim : IsKuratowskiLimit C L) (hbound : ∃ R : ℝ, ∀ n, ∀ v ∈ C n, ‖v‖ ≤ R) :
    IsKuratowskiLimit (fun n ↦ transHomogHull (C n)) (transHomogHull L) := by
  rw [isKuratowskiLimit_iff_exists_tendsto_and_subseq] at hlim ⊢
  obtain ⟨R, hR⟩ := hbound
  refine ⟨?_, ?_⟩
  · rintro x hx
    rw [mem_transHomogHull_iff] at hx
    obtain ⟨v, hv, delta, rfl⟩ := hx
    obtain ⟨u, hu_lim, hu_mem⟩ := hlim.1 v hv
    refine ⟨fun n i ↦ u n i + delta, ?_,
      hu_mem.mono fun n hn ↦ mem_transHomogHull_iff.mpr ⟨u n, hn, delta, rfl⟩⟩
    rw [tendsto_pi_nhds] at hu_lim ⊢; exact fun i ↦ (hu_lim i).add tendsto_const_nhds
  · intro x φ u hφ hu_lim hu_mem
    have hex : ∀ k, ∃ v ∈ C (φ k), ∃ delta : ℝ, u k = fun i ↦ v i + delta := fun k ↦
      mem_transHomogHull_iff.mp (hu_mem k)
    choose v hv delta hu_eq using hex
    rw [mem_transHomogHull_iff]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have hv_lim : Tendsto v atTop (𝓝 (0 : Fin 0 → ℝ)) :=
        tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ by ext i; exact Fin.elim0 i)
      exact ⟨0, hlim.2 0 φ v hφ hv_lim hv, 0, funext fun i ↦ Fin.elim0 i⟩
    · let i₀ : Fin d := ⟨0, hd⟩
      have hcomp_v : IsCompact (Metric.closedBall (0 : Fin d → ℝ) R) := isCompact_closedBall 0 R
      obtain ⟨v₀, _, ψ, hψ, hv_lim⟩ := hcomp_v.tendsto_subseq fun k ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR (φ k) (v k) (hv k)
      have hv₀L : v₀ ∈ L := hlim.2 v₀ (φ ∘ ψ) (v ∘ ψ) (hφ.comp hψ) hv_lim (fun k ↦ hv (ψ k))
      have hdelta_lim : Tendsto (fun k ↦ delta (ψ k)) atTop (𝓝 (x i₀ - v₀ i₀)) := by
        have hx0 := (tendsto_pi_nhds.mp (hu_lim.comp hψ.tendsto_atTop) i₀).sub
          (tendsto_pi_nhds.mp hv_lim i₀)
        refine hx0.congr fun k ↦ ?_
        have h := congrFun (hu_eq (ψ k)) i₀
        dsimp only [Function.comp_apply]; linarith
      refine ⟨v₀, hv₀L, x i₀ - v₀ i₀, funext fun i ↦ ?_⟩
      have hlim1 : Tendsto (fun k ↦ u (ψ k) i) atTop (𝓝 (x i)) :=
        tendsto_pi_nhds.mp (hu_lim.comp hψ.tendsto_atTop) i
      have hlim2 : Tendsto (fun k ↦ v (ψ k) i + delta (ψ k)) atTop (𝓝 (v₀ i + (x i₀ - v₀ i₀))) :=
        (tendsto_pi_nhds.mp hv_lim i).add hdelta_lim
      have heq : (fun k ↦ v (ψ k) i + delta (ψ k)) = fun k ↦ u (ψ k) i :=
        funext fun k ↦ (congrFun (hu_eq (ψ k)) i).symm
      rw [heq] at hlim2
      exact tendsto_nhds_unique hlim1 hlim2

/-- Painlevé–Kuratowski convergence of $(C_n + K) \cap \mathbb{R}_+^{m+n} \to
(L + K) \cap \mathbb{R}_+^{m+n}$ under uniform boundedness of $\{C_n\}$ and
$C_n \subseteq \mathbb{R}_+^{m+n}$. -/
theorem isKuratowskiLimit_add_freeDisposalCone_inter {m n : ℕ}
    {C : ℕ → Set ((Fin m → ℝ) × (Fin n → ℝ))} {L : Set ((Fin m → ℝ) × (Fin n → ℝ))}
    (hlim : IsKuratowskiLimit C L)
    (hbound : ∃ R : ℝ, ∀ r, ∀ v ∈ C r, dist v 0 ≤ R)
    (hsub : ∀ r, C r ⊆ nonnegOrthant m ×ˢ nonnegOrthant n) :
    IsKuratowskiLimit
      (fun r ↦ (C r + freeDisposalCone m n) ∩ (nonnegOrthant m ×ˢ nonnegOrthant n))
      ((L + freeDisposalCone m n) ∩ (nonnegOrthant m ×ˢ nonnegOrthant n)) := by
  rw [isKuratowskiLimit_iff_exists_tendsto_and_subseq] at hlim ⊢
  obtain ⟨R, hR⟩ := hbound
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨⟨⟨cx, cy⟩, hcL, ⟨kx, ky⟩, hkK, heq⟩, hx, hy⟩
    have hcx_le : ∀ i, cx i ≤ x i := fun i ↦ by
      have h := congr_fun (congrArg Prod.fst heq) i; simp only [Prod.fst_add, Pi.add_apply] at h
      linarith [(mem_freeDisposalCone_iff.mp hkK).1 i]
    have hcy_ge : ∀ j, y j ≤ cy j := fun j ↦ by
      have h := congr_fun (congrArg Prod.snd heq) j; simp only [Prod.snd_add, Pi.add_apply] at h
      linarith [(mem_freeDisposalCone_iff.mp hkK).2 j]
    obtain ⟨u, hu_lim, hu_mem⟩ := hlim.1 (cx, cy) hcL
    refine ⟨fun r ↦ (fun i ↦ max ((u r).1 i) (x i), fun j ↦ min ((u r).2 j) (y j)), ?_,
      hu_mem.mono fun r hr ↦ ?_⟩
    · have hu1 : Tendsto (fun r ↦ (u r).1) atTop (𝓝 cx) := continuous_fst.continuousAt.tendsto.comp
        hu_lim
      have hu2 : Tendsto (fun r ↦ (u r).2) atTop (𝓝 cy) := continuous_snd.continuousAt.tendsto.comp
        hu_lim
      rw [nhds_prod_eq]
      refine Tendsto.prodMk (tendsto_pi_nhds.mpr fun i ↦ ?_) (tendsto_pi_nhds.mpr fun j ↦ ?_)
      · simpa [max_eq_right (hcx_le i)] using
          (tendsto_pi_nhds.mp hu1 i).max (tendsto_const_nhds (x := x i))
      · simpa [min_eq_right (hcy_ge j)] using
          (tendsto_pi_nhds.mp hu2 j).min (tendsto_const_nhds (x := y j))
    · have hur_nn := hsub r hr
      refine ⟨⟨u r, hr, (fun i ↦ max ((u r).1 i) (x i) - (u r).1 i,
        fun j ↦ min ((u r).2 j) (y j) - (u r).2 j), mem_freeDisposalCone_iff.mpr
          ⟨fun i ↦ sub_nonneg.mpr (le_max_left _ _), fun j ↦ sub_nonpos.mpr (min_le_left _ _)⟩,
        by ext i <;> simp⟩, ⟨fun i ↦ le_max_of_le_right (hx i), fun j ↦ le_min (hur_nn.2 j) (hy j)⟩⟩
  · rintro z φ w hφ hw_lim hw_mem
    have hz_nn : z ∈ nonnegOrthant m ×ˢ nonnegOrthant n :=
      ((isClosed_nonnegOrthant m).prod (isClosed_nonnegOrthant n)).mem_of_tendsto hw_lim
        (Eventually.of_forall fun k ↦ (hw_mem k).2)
    have hex : ∀ k, ∃ c ∈ C (φ k), ∃ d ∈ freeDisposalCone m n, c + d = w k := fun k ↦ (hw_mem k).1
    choose c hc d hd hcd using hex
    have hcomp : IsCompact (Metric.closedBall (0 : (Fin m → ℝ) × (Fin n → ℝ)) R) :=
      isCompact_closedBall 0 R
    obtain ⟨c₀, _, ψ, hψ, hc_lim⟩ := hcomp.tendsto_subseq fun k ↦
      Metric.mem_closedBall.mpr (hR (φ k) (c k) (hc k))
    have hc₀L : c₀ ∈ L := hlim.2 c₀ (φ ∘ ψ) (c ∘ ψ) (hφ.comp hψ) hc_lim (fun k ↦ hc (ψ k))
    have hd_lim : Tendsto (fun k ↦ d (ψ k)) atTop (𝓝 (z - c₀)) := by
      have hsub_lim := (hw_lim.comp hψ.tendsto_atTop).sub hc_lim
      refine hsub_lim.congr fun k ↦ ?_
      dsimp only [Function.comp_apply]; rw [← hcd (ψ k), add_sub_cancel_left]
    have hdK : z - c₀ ∈ freeDisposalCone m n :=
      (isClosed_freeDisposalCone m n).mem_of_tendsto hd_lim (Eventually.of_forall fun k ↦ hd (ψ k))
    exact ⟨⟨c₀, hc₀L, z - c₀, hdK, add_sub_cancel _ _⟩, hz_nn⟩

private lemma sum_mul_pos_of_simplex_local {l : ℕ} {s f : Fin l → ℝ} (hs0 : ∀ k, 0 ≤ s k)
    (hs1 : ∑ k, s k = 1) (hf : ∀ k, 0 < f k) : 0 < ∑ k, s k * f k := by
  have hne : (Finset.univ : Finset (Fin l)).Nonempty := by
    by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; simp [he] at hs1
  have hex : ∃ k, 0 < s k := by
    by_contra h; push Not at h
    have hz : ∑ k, s k = 0 := Finset.sum_eq_zero fun k _ ↦ le_antisymm (h k) (hs0 k)
    linarith
  obtain ⟨k₀, hk₀⟩ := hex
  exact lt_of_lt_of_le (mul_pos hk₀ (hf k₀))
    (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hs0 k) (hf k).le) (Finset.mem_univ k₀))

private lemma sigmaConvexHull_coord_nonneg {l d : ℕ} (α : ℝ) {A : Fin l → Fin d → ℝ}
    (hA : ∀ k q, 0 ≤ A k q) {x : Fin d → ℝ} (hx : x ∈ sigmaConvexHull α A) (q : Fin d) :
    0 ≤ x q := by
  obtain ⟨s, hs0, hs1, hxq⟩ := hx
  rw [hxq q]
  rcases lt_trichotomy α 0 with hα | rfl | hα
  · have hS_pos : 0 < ∑ k, s k * Real.exp (α * A k q) :=
      sum_mul_pos_of_simplex_local hs0 hs1 fun k ↦ Real.exp_pos _
    have hle1 : ∑ k, s k * Real.exp (α * A k q) ≤ 1 := by
      calc ∑ k, s k * Real.exp (α * A k q) ≤ ∑ k, s k * 1 := Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
              hα.le (hA k q))) (hs0 k)
        _ = 1 := by simp [hs1]
    exact mul_nonneg_of_nonpos_of_nonpos (one_div_nonpos.mpr hα.le) (Real.log_nonpos hS_pos.le hle1)
  · simp
  · have hge1 : 1 ≤ ∑ k, s k * Real.exp (α * A k q) := by
      calc (1 : ℝ) = ∑ k, s k * 1 := by simp [hs1]
        _ ≤ ∑ k, s k * Real.exp (α * A k q) := Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (Real.one_le_exp (mul_nonneg hα.le (hA k q))) (hs0 k)
    exact mul_nonneg (one_div_nonneg.mpr hα.le) (Real.log_nonneg hge1)

private lemma sigmaProdConvexHull_bdd {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    ∃ R : ℝ, ∀ α : ℝ, ∀ p ∈ sigmaProdConvexHull α A, dist p 0 ≤ R := by
  let R : ℝ := ∑ k : Fin l, (∑ i : Fin m, |(A k).1 i|) +
    ∑ k : Fin l, (∑ j : Fin n, |(A k).2 j|)
  refine ⟨R, fun α p hp ↦ ?_⟩
  rw [mem_sigmaProdConvexHull_local] at hp
  rcases hp with ⟨s, hs0, hs1, hpi, hpj⟩
  have hbound : ∀ {d : ℕ} (M : ℝ) (f : Fin l → Fin d → ℝ) (hM : ∀ k q, |f k q| ≤ M)
      (x : Fin d → ℝ) (hx : ∀ q, x q = (1 / α) * Real.log (∑ k, s k * Real.exp (α * f k q))),
      0 ≤ M → ∀ q, |x q| ≤ M := fun M f hM x hx hM0 q ↦ by
    rw [hx q]
    have hS_pos : 0 < ∑ k, s k * Real.exp (α * f k q) :=
      sum_mul_pos_of_simplex_local hs0 hs1 fun k ↦ Real.exp_pos _
    rcases lt_trichotomy α 0 with hα | rfl | hα
    · have hlo : Real.exp (α * M) ≤ ∑ k, s k * Real.exp (α * f k q) := by
        calc Real.exp (α * M) = ∑ k, s k * Real.exp (α * M) :=
              by rw [← Finset.sum_mul, hs1, one_mul]
          _ ≤ ∑ k, s k * Real.exp (α * f k q) := Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                (mul_le_mul_of_nonpos_left (le_trans (le_abs_self _) (hM k q)) hα.le)) (hs0 k)
      have hhi : ∑ k, s k * Real.exp (α * f k q) ≤ Real.exp (α * (-M)) := by
        calc ∑ k, s k * Real.exp (α * f k q) ≤ ∑ k, s k * Real.exp (α * (-M)) :=
              Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                (mul_le_mul_of_nonpos_left (neg_le.mp ((neg_le_abs _).trans (hM k q))) hα.le))
                (hs0 k)
          _ = Real.exp (α * (-M)) := by rw [← Finset.sum_mul, hs1, one_mul]
      have hl1 : (1 / α) * Real.log (∑ k, s k * Real.exp (α * f k q)) ≤ M := by
        rw [one_div_mul_eq_div, div_le_iff_of_neg hα]
        have hlg := Real.log_le_log (Real.exp_pos _) hlo
        rw [Real.log_exp] at hlg; linarith
      have hl2 : -M ≤ (1 / α) * Real.log (∑ k, s k * Real.exp (α * f k q)) := by
        rw [one_div_mul_eq_div, le_div_iff_of_neg hα]
        have hlg := Real.log_le_log hS_pos hhi
        rw [Real.log_exp] at hlg; linarith
      exact abs_le.mpr ⟨hl2, hl1⟩
    · simp [hM0]
    · have hlo : Real.exp (α * (-M)) ≤ ∑ k, s k * Real.exp (α * f k q) := by
        calc Real.exp (α * (-M)) = ∑ k, s k * Real.exp (α * (-M)) :=
              by rw [← Finset.sum_mul, hs1, one_mul]
          _ ≤ ∑ k, s k * Real.exp (α * f k q) := Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_left (neg_le.mp ((neg_le_abs _).trans (hM k q))) hα.le))
                (hs0 k)
      have hhi : ∑ k, s k * Real.exp (α * f k q) ≤ Real.exp (α * M) := by
        calc ∑ k, s k * Real.exp (α * f k q) ≤ ∑ k, s k * Real.exp (α * M) :=
              Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hM k q)) hα.le)) (hs0 k)
          _ = Real.exp (α * M) := by rw [← Finset.sum_mul, hs1, one_mul]
      have hl1 : -M ≤ (1 / α) * Real.log (∑ k, s k * Real.exp (α * f k q)) := by
        rw [one_div_mul_eq_div, le_div_iff₀ hα]
        have hlg := Real.log_le_log (Real.exp_pos _) hlo
        rw [Real.log_exp] at hlg; linarith
      have hl2 : (1 / α) * Real.log (∑ k, s k * Real.exp (α * f k q)) ≤ M := by
        rw [one_div_mul_eq_div, div_le_iff₀ hα]
        have hlg := Real.log_le_log hS_pos hhi
        rw [Real.log_exp] at hlg; linarith
      exact abs_le.mpr ⟨hl1, hl2⟩
  have hM0 : 0 ≤ R := add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hM1 : ∀ k i, |(A k).1 i| ≤ R := fun k i ↦
    ((Finset.single_le_sum (fun i' _ ↦ abs_nonneg ((A k).1 i')) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (fun k' _ ↦ Finset.sum_nonneg fun i' _ ↦ abs_nonneg ((A k').1 i'))
        (Finset.mem_univ k))).trans (le_add_of_nonneg_right
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have hM2 : ∀ k j, |(A k).2 j| ≤ R := fun k j ↦
    ((Finset.single_le_sum (fun j' _ ↦ abs_nonneg ((A k).2 j')) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k' _ ↦ Finset.sum_nonneg fun j' _ ↦ abs_nonneg ((A k').2 j'))
        (Finset.mem_univ k))).trans (le_add_of_nonneg_left
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  rw [Prod.dist_eq, max_le_iff]
  refine ⟨(dist_pi_le_iff hM0).mpr fun i ↦ by
      simpa [Real.dist_eq] using hbound R _ hM1 p.1 hpi hM0 i,
    (dist_pi_le_iff hM0).mpr fun j ↦ by
      simpa [Real.dist_eq] using hbound R _ hM2 p.2 hpj hM0 j⟩

private lemma isKuratowskiLimit_empty {X : Type*} [TopologicalSpace X] :
    IsKuratowskiLimit (fun _ : ℕ ↦ (∅ : Set X)) ∅ := ⟨by simp, by simp⟩

/-- Painlevé–Kuratowski convergence of quantized VRS technologies $T_{\mathbb{Q}_{\alpha_r}, V}(A)
\to T_{\mathbb{Q}_\infty, V}(A)$ as $\alpha_r \to +\infty$, for nonnegative finite data $A$. -/
theorem isKuratowskiLimit_quantizedVRSTech_atTop {l m n : ℕ}
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)}
    (hA : ∀ k, (A k).1 ∈ nonnegOrthant m ∧ (A k).2 ∈ nonnegOrthant n)
    {α : ℕ → ℝ} (hα : Tendsto α atTop atTop) :
    IsKuratowskiLimit (fun r ↦ quantizedVRSTech (α r) A) (tropVRSTechMax A) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have h1 : ∀ r, quantizedVRSTech (α r) A = ∅ := fun r ↦ by
      ext ⟨x, y⟩; simp only [mem_quantizedVRSTech_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, _, _, _, hs1, _⟩; simp at hs1
    have h2 : tropVRSTechMax A = ∅ := by
      ext ⟨x, y⟩; simp only [mem_tropVRSTechMax_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, _, _, ht0, _⟩; simp at ht0
    simp_rw [h1, h2]; exact isKuratowskiLimit_empty
  · simp_rw [quantizedVRSTech_eq_sigmaConvexHull_add_cone, tropVRSTechMax_eq_hull_add_cone]
    obtain ⟨R, hR⟩ := sigmaProdConvexHull_bdd A
    have hsub : ∀ r, sigmaProdConvexHull (α r) A ⊆ nonnegOrthant m ×ˢ nonnegOrthant n := by
      rintro r ⟨x, y⟩ hp
      rw [sigmaProdConvexHull_eq_preimage_sigmaConvexHull] at hp
      have hAnn : ∀ k q, 0 ≤ prodJoinHomeo m n (A k) q := fun k q ↦ by
        rw [prodJoinHomeo_apply_local']
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) q
        · simpa [Fin.append_left] using (hA k).1 i
        · simpa [Fin.append_right] using (hA k).2 j
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · have hi := sigmaConvexHull_coord_nonneg (α r) hAnn hp (Fin.castAdd n i)
        simpa [prodJoinHomeo_apply_local', Fin.append_left] using hi
      · have hj := sigmaConvexHull_coord_nonneg (α r) hAnn hp (Fin.natAdd m j)
        simpa [prodJoinHomeo_apply_local', Fin.append_right] using hj
    have hlim_hull : IsKuratowskiLimit (fun r ↦ sigmaProdConvexHull (α r) A)
        (tropProdConvexHullMax A) := by
      simp_rw [sigmaProdConvexHull_eq_preimage_sigmaConvexHull,
        tropProdConvexHullMax_eq_preimage_maxPlus]
      exact isKuratowskiLimit_preimage_homeo (prodJoinHomeo m n)
        (sigmaConvexHull_isKuratowskiLimit_maxPlus hl _ hα)
    exact isKuratowskiLimit_add_freeDisposalCone_inter hlim_hull ⟨R, fun r ↦ hR (α r)⟩ hsub

/-- Painlevé–Kuratowski convergence of quantized VRS technologies $T_{\mathbb{Q}_{\alpha_r}, V}(A)
\to T_{\mathbb{Q}_{-\infty}, V}(A)$ as $\alpha_r \to -\infty$, for nonnegative finite data $A$. -/
theorem isKuratowskiLimit_quantizedVRSTech_atBot {l m n : ℕ}
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)}
    (hA : ∀ k, (A k).1 ∈ nonnegOrthant m ∧ (A k).2 ∈ nonnegOrthant n)
    {α : ℕ → ℝ} (hα : Tendsto α atTop atBot) :
    IsKuratowskiLimit (fun r ↦ quantizedVRSTech (α r) A) (tropVRSTechMin A) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have h1 : ∀ r, quantizedVRSTech (α r) A = ∅ := fun r ↦ by
      ext ⟨x, y⟩; simp only [mem_quantizedVRSTech_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, _, _, _, hs1, _⟩; simp at hs1
    have h2 : tropVRSTechMin A = ∅ := by
      ext ⟨x, y⟩; simp only [mem_tropVRSTechMin_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, _, _, ht0, _⟩; simp at ht0
    simp_rw [h1, h2]; exact isKuratowskiLimit_empty
  · simp_rw [quantizedVRSTech_eq_sigmaConvexHull_add_cone, tropVRSTechMin_eq_hull_add_cone]
    obtain ⟨R, hR⟩ := sigmaProdConvexHull_bdd A
    have hsub : ∀ r, sigmaProdConvexHull (α r) A ⊆ nonnegOrthant m ×ˢ nonnegOrthant n := by
      rintro r ⟨x, y⟩ hp
      rw [sigmaProdConvexHull_eq_preimage_sigmaConvexHull] at hp
      have hAnn : ∀ k q, 0 ≤ prodJoinHomeo m n (A k) q := fun k q ↦ by
        rw [prodJoinHomeo_apply_local']
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) q
        · simpa [Fin.append_left] using (hA k).1 i
        · simpa [Fin.append_right] using (hA k).2 j
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · have hi := sigmaConvexHull_coord_nonneg (α r) hAnn hp (Fin.castAdd n i)
        simpa [prodJoinHomeo_apply_local', Fin.append_left] using hi
      · have hj := sigmaConvexHull_coord_nonneg (α r) hAnn hp (Fin.natAdd m j)
        simpa [prodJoinHomeo_apply_local', Fin.append_right] using hj
    have hlim_hull : IsKuratowskiLimit (fun r ↦ sigmaProdConvexHull (α r) A)
        (tropProdConvexHullMin A) := by
      simp_rw [sigmaProdConvexHull_eq_preimage_sigmaConvexHull,
        tropProdConvexHullMin_eq_preimage_minPlus]
      exact isKuratowskiLimit_preimage_homeo (prodJoinHomeo m n)
        (sigmaConvexHull_isKuratowskiLimit_minPlus hl _ hα)
    exact isKuratowskiLimit_add_freeDisposalCone_inter hlim_hull ⟨R, fun r ↦ hR (α r)⟩ hsub

private lemma quantizedCRSTech_eq_nonneg_of_m_zero {l n : ℕ} (hl : 0 < l) {α : ℝ} (hα : 0 < α)
    (A : Fin l → (Fin 0 → ℝ) × (Fin n → ℝ)) :
    quantizedCRSTech α A = nonnegOrthant 0 ×ˢ nonnegOrthant n := by
  ext ⟨x, y⟩; simp only [mem_quantizedCRSTech_iff, Set.mem_prod]; constructor
  · rintro ⟨hx, hy, _⟩; exact ⟨hx, hy⟩
  · rintro ⟨hx, hy⟩
    let k₀ : Fin l := ⟨0, hl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨hx, hy, fun k ↦ if k = k₀ then 1 else 0,
        fun k ↦ by dsimp only; split_ifs <;> norm_num, ⟨k₀, by simp⟩,
        fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩
    · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
      let c : ℝ := Real.exp (α * (⨆ j : Fin n, y j - (A k₀).2 j))
      refine ⟨hx, hy, fun k ↦ if k = k₀ then c else 0,
        fun k ↦ by dsimp only; split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl],
        ⟨k₀, by simpa [c] using Real.exp_pos _⟩, fun i ↦ Fin.elim0 i, fun j ↦ ?_⟩
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hle : y j - (A k₀).2 j ≤ ⨆ j', y j' - (A k₀).2 j' :=
        le_ciSup (Set.finite_range fun j' ↦ y j' - (A k₀).2 j').bddAbove j
      rw [one_div_mul_eq_div, le_div_iff₀ hα]
      dsimp only [c]; rw [← Real.exp_add, Real.log_exp]; nlinarith

private lemma quantizedCRSTech_eq_nonneg_of_n_zero {l m : ℕ} (hl : 0 < l) {α : ℝ} (hα : α < 0)
    (A : Fin l → (Fin m → ℝ) × (Fin 0 → ℝ)) :
    quantizedCRSTech α A = nonnegOrthant m ×ˢ nonnegOrthant 0 := by
  ext ⟨x, y⟩; simp only [mem_quantizedCRSTech_iff, Set.mem_prod]; constructor
  · rintro ⟨hx, hy, _⟩; exact ⟨hx, hy⟩
  · rintro ⟨hx, hy⟩
    let k₀ : Fin l := ⟨0, hl⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨hx, hy, fun k ↦ if k = k₀ then 1 else 0,
        fun k ↦ by dsimp only; split_ifs <;> norm_num, ⟨k₀, by simp⟩,
        fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩
    · have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
      let c : ℝ := Real.exp (α * (⨅ i : Fin m, x i - (A k₀).1 i))
      refine ⟨hx, hy, fun k ↦ if k = k₀ then c else 0,
        fun k ↦ by dsimp only; split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl],
        ⟨k₀, by simpa [c] using Real.exp_pos _⟩, fun i ↦ ?_, fun j ↦ Fin.elim0 j⟩
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hle : (⨅ i', x i' - (A k₀).1 i') ≤ x i - (A k₀).1 i :=
        ciInf_le (Set.finite_range fun i' ↦ x i' - (A k₀).1 i').bddBelow i
      rw [one_div_mul_eq_div, div_le_iff_of_neg hα]
      dsimp only [c]; rw [← Real.exp_add, Real.log_exp]; nlinarith

private lemma tropCRSTechMax_eq_nonneg_of_m_zero {l n : ℕ} (hl : 0 < l)
    (A : Fin l → (Fin 0 → ℝ) × (Fin n → ℝ)) :
    tropCRSTechMax A = nonnegOrthant 0 ×ˢ nonnegOrthant n := by
  ext ⟨x, y⟩; simp only [mem_tropCRSTechMax_iff, Set.mem_prod]; constructor
  · rintro ⟨hx, hy, _⟩; exact ⟨hx, hy⟩
  · rintro ⟨hx, hy⟩
    let k₀ : Fin l := ⟨0, hl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨hx, hy, fun k ↦ if k = k₀ then 0 else ⊥, ⟨k₀, by simp⟩,
        fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩
    · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
      refine ⟨hx, hy, fun k ↦ if k = k₀ then ((⨆ j : Fin n, y j - (A k₀).2 j : ℝ) : WithBot ℝ)
        else ⊥, ⟨k₀, by simp⟩, fun i ↦ Fin.elim0 i, fun j ↦
          le_ciSup_of_le (Set.finite_range _).bddAbove k₀ ?_⟩
      simp only [↓reduceIte, ← WithBot.coe_add, WithBot.coe_le_coe]
      linarith [le_ciSup (Set.finite_range fun j' : Fin n ↦ y j' - (A k₀).2 j').bddAbove j]

private lemma tropCRSTechMin_eq_nonneg_of_n_zero {l m : ℕ} (hl : 0 < l)
    (A : Fin l → (Fin m → ℝ) × (Fin 0 → ℝ)) :
    tropCRSTechMin A = nonnegOrthant m ×ˢ nonnegOrthant 0 := by
  ext ⟨x, y⟩; simp only [mem_tropCRSTechMin_iff, Set.mem_prod]; constructor
  · rintro ⟨hx, hy, _⟩; exact ⟨hx, hy⟩
  · rintro ⟨hx, hy⟩
    let k₀ : Fin l := ⟨0, hl⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨hx, hy, fun k ↦ if k = k₀ then 0 else ⊤, ⟨k₀, by simp⟩,
        fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩
    · have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
      refine ⟨hx, hy, fun k ↦ if k = k₀ then ((⨅ i : Fin m, x i - (A k₀).1 i : ℝ) : WithTop ℝ)
        else ⊤, ⟨k₀, by simp⟩, fun i ↦ ciInf_le_of_le (Set.finite_range _).bddBelow k₀ ?_,
        fun j ↦ Fin.elim0 j⟩
      simp only [↓reduceIte, ← WithTop.coe_add, WithTop.coe_le_coe]
      linarith [ciInf_le (Set.finite_range fun i' : Fin m ↦ x i' - (A k₀).1 i').bddBelow i]

/-- Painlevé–Kuratowski convergence of quantized CRS technologies $T_{\mathbb{Q}_{\alpha_r}, C}(A)
\to T_{\mathbb{Q}_\infty, C}(A)$ as $\alpha_r \to +\infty$, for arbitrary finite data $A$. -/
theorem isKuratowskiLimit_quantizedCRSTech_atTop {l m n : ℕ}
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) {α : ℕ → ℝ} (hα : Tendsto α atTop atTop) :
    IsKuratowskiLimit (fun r ↦ quantizedCRSTech (α r) A) (tropCRSTechMax A) := by
  classical
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have h1 : ∀ r, quantizedCRSTech (α r) A = ∅ := fun r ↦ by
      ext ⟨x, y⟩; simp only [mem_quantizedCRSTech_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, _, _, _, ⟨k, _⟩, _⟩; exact Fin.elim0 k
    have h2 : tropCRSTechMax A = ∅ := by
      ext ⟨x, y⟩; simp only [mem_tropCRSTechMax_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, _, _, ⟨k, _⟩, _⟩; exact Fin.elim0 k
    simp_rw [h1, h2]; exact isKuratowskiLimit_empty
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hST : ∀ᶠ r in atTop, nonnegOrthant 0 ×ˢ nonnegOrthant n = quantizedCRSTech (α r) A :=
      (hα.eventually_gt_atTop 0).mono fun r hr ↦
        (quantizedCRSTech_eq_nonneg_of_m_zero hl hr A).symm
    rw [tropCRSTechMax_eq_nonneg_of_m_zero hl A]
    exact isKuratowskiLimit_congr hST (by
      rw [isKuratowskiLimit_iff_exists_tendsto_and_subseq]
      exact ⟨fun z hz ↦ ⟨fun _ ↦ z, tendsto_const_nhds, Eventually.of_forall fun _ ↦ hz⟩,
        fun z _ u _ hu hmem ↦ ((isClosed_nonnegOrthant 0).prod
          (isClosed_nonnegOrthant n)).mem_of_tendsto hu (Eventually.of_forall hmem)⟩)
  · have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
    have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    rw [isKuratowskiLimit_iff_exists_tendsto_and_subseq]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, y⟩ hxy
      rw [mem_tropCRSTechMax_iff] at hxy
      rcases hxy with ⟨hx, hy, t, ⟨k₀, hk₀⟩, hle, hge⟩
      let s : ℕ → Fin l → ℝ := fun r k ↦
        match t k with | ⊥ => 0 | (c : ℝ) => Real.exp (α r * c)
      have hs0 : ∀ r k, 0 ≤ s r k := fun r k ↦ by
        dsimp only [s]; cases t k using WithBot.recBotCoe <;> simp [(Real.exp_pos _).le]
      have hspos : ∀ r, ∃ k, 0 < s r k := fun r ↦ ⟨k₀, by
        cases htk : t k₀ using WithBot.recBotCoe with
        | bot => exact absurd htk hk₀ | coe c => simp [s, htk, Real.exp_pos]⟩
      let u : ℕ → (Fin m → ℝ) × (Fin n → ℝ) := fun r ↦
        (fun i ↦ max (x i) ((1 / α r) * Real.log (∑ k, s r k * Real.exp (α r * (A k).1 i))), y)
      refine ⟨u, ?_, (hα.eventually_gt_atTop 0).mono fun r hr ↦ ?_⟩
      · have hlog_le : ∀ᶠ r in atTop, ∀ i,
            max (x i) ((1 / α r) * Real.log (∑ k, s r k * Real.exp (α r * (A k).1 i))) ≤
              x i + Real.log (l : ℝ) / α r :=
          (hα.eventually_gt_atTop 0).mono fun r hr i ↦ by
            have hsum_pos : 0 < ∑ k, s r k * Real.exp (α r * (A k).1 i) := by
              obtain ⟨k₁, hk₁⟩ := hspos r
              exact lt_of_lt_of_le (mul_pos hk₁ (Real.exp_pos _))
                (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hs0 r k) (Real.exp_pos _).le)
                  (Finset.mem_univ k₁))
            have hterm_le : ∀ k, s r k * Real.exp (α r * (A k).1 i) ≤ Real.exp (α r * x i) :=
              fun k ↦ by
              dsimp only [s]
              cases htk : t k using WithBot.recBotCoe with
              | bot => simp only [zero_mul]; exact (Real.exp_pos _).le
              | coe c =>
                have hci := (le_ciSup (Set.finite_range
                  fun k' ↦ t k' + ((A k').1 i : WithBot ℝ)).bddAbove k).trans (hle i)
                rw [htk, ← WithBot.coe_add, WithBot.coe_le_coe] at hci
                simp only [← Real.exp_add, ← mul_add]
                exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hci hr.le)
            have hsum_le : ∑ k, s r k * Real.exp (α r * (A k).1 i) ≤
                (l : ℝ) * Real.exp (α r * x i) := by
              calc ∑ k : Fin l, s r k * Real.exp (α r * (A k).1 i) ≤
                    ∑ _k : Fin l, Real.exp (α r * x i) := Finset.sum_le_sum fun k _ ↦ hterm_le k
                _ = (l : ℝ) * Real.exp (α r * x i) := by simp
            have hlog_bd : (1 / α r) * Real.log (∑ k, s r k * Real.exp (α r * (A k).1 i)) ≤
                x i + Real.log (l : ℝ) / α r := by
              rw [one_div_mul_eq_div, div_le_iff₀ hr]
              have hll := Real.log_le_log hsum_pos hsum_le
              rw [Real.log_mul (Nat.cast_pos.mpr hl).ne' (Real.exp_pos _).ne', Real.log_exp] at hll
              have : (x i + Real.log (l : ℝ) / α r) * α r = Real.log (l : ℝ) + α r * x i := by
                rw [add_mul, div_mul_cancel₀ _ hr.ne', add_comm (x i * α r), mul_comm (x i)]
              linarith
            have hlog_l : 0 ≤ Real.log (l : ℝ) := Real.log_natCast_nonneg l
            exact max_le (le_add_of_nonneg_right (div_nonneg hlog_l hr.le)) hlog_bd
        have h1 : Tendsto (fun r ↦ (u r).1) atTop (𝓝 x) := tendsto_pi_nhds.mpr fun i ↦ by
          have ht_div : Tendsto (fun r ↦ x i + Real.log (l : ℝ) / α r) atTop (𝓝 (x i)) := by
            simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hα)
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_div
            (Eventually.of_forall fun r ↦ le_max_left _ _) (hlog_le.mono fun r hr ↦ hr i)
        change Tendsto (fun r ↦ ((u r).1, y)) atTop (𝓝 (x, y))
        rw [nhds_prod_eq]
        exact h1.prodMk tendsto_const_nhds
      · rw [mem_quantizedCRSTech_iff]
        refine ⟨fun i ↦ le_max_of_le_left (hx i), hy, s r, hs0 r, hspos r,
          fun i ↦ le_max_right _ _, fun j ↦ ?_⟩
        obtain ⟨k₁, hk₁⟩ := exists_eq_ciSup_of_finite (f := fun k ↦ t k + ((A k).2 j : WithBot ℝ))
        have hgej : (y j : WithBot ℝ) ≤ t k₁ + ((A k₁).2 j : WithBot ℝ) := (hge j).trans_eq hk₁.symm
        have htk₁ : t k₁ ≠ ⊥ := fun hb ↦ by simp [hb] at hgej
        lift t k₁ to ℝ using htk₁ with c₁ hc₁
        rw [← WithBot.coe_add, WithBot.coe_le_coe] at hgej
        have hle_sum : Real.exp (α r * y j) ≤ ∑ k, s r k * Real.exp (α r * (A k).2 j) := by
          have hterm : Real.exp (α r * y j) ≤ s r k₁ * Real.exp (α r * (A k₁).2 j) := by
            dsimp only [s]; simp only [← hc₁, ← Real.exp_add, ← mul_add]
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hgej hr.le)
          exact hterm.trans (Finset.single_le_sum
            (f := fun k ↦ s r k * Real.exp (α r * (A k).2 j))
            (fun k _ ↦ mul_nonneg (hs0 r k) (Real.exp_pos _).le) (Finset.mem_univ k₁))
        rw [one_div_mul_eq_div, le_div_iff₀ hr, mul_comm (y j)]
        exact (Real.log_exp (α r * y j)).symm.trans_le (Real.log_le_log (Real.exp_pos _) hle_sum)
    · rintro ⟨x, y⟩ φ u hφ hu_lim hu_mem
      have hnn : x ∈ nonnegOrthant m ∧ y ∈ nonnegOrthant n :=
        ((isClosed_nonnegOrthant m).prod (isClosed_nonnegOrthant n)).mem_of_tendsto hu_lim
          (Eventually.of_forall fun k ↦
            let h := mem_quantizedCRSTech_iff.mp (hu_mem k); ⟨h.1, h.2.1⟩)
      have hbound_seq : ∀ᶠ k in atTop, ∀ j : Fin n,
          (u k).2 j ≤ (⨆ r : Fin l, (⨅ i : Fin m, (u k).1 i - (A r).1 i) + (A r).2 j) +
            Real.log (l : ℝ) / α (φ k) := (hφ.tendsto_atTop.eventually
        (hα.eventually_gt_atTop 0)).mono fun k hk j ↦ by
          obtain ⟨_, _, s, hs0, hspos, hle, hge⟩ := mem_quantizedCRSTech_iff.mp (hu_mem k)
          have hterm : ∀ r : Fin l, s r * Real.exp (α (φ k) * (A r).2 j) ≤
              Real.exp (α (φ k) * ((⨅ i : Fin m, (u k).1 i - (A r).1 i) + (A r).2 j)) :=
            fun r ↦ by
            rcases eq_or_lt_of_le (hs0 r) with hsr0 | hsr_pos
            · simpa [← hsr0] using (Real.exp_pos _).le
            · have hs_le_i : ∀ i : Fin m, s r * Real.exp (α (φ k) * (A r).1 i) ≤
                  Real.exp (α (φ k) * (u k).1 i) := fun i ↦ by
                have hi := hle i
                have hS_pos : 0 < ∑ r', s r' * Real.exp (α (φ k) * (A r').1 i) := by
                  obtain ⟨r₁, hr₁⟩ := hspos
                  exact lt_of_lt_of_le (mul_pos hr₁ (Real.exp_pos _)) (Finset.single_le_sum
                    (fun r' _ ↦ mul_nonneg (hs0 r') (Real.exp_pos _).le) (Finset.mem_univ r₁))
                rw [one_div_mul_eq_div, div_le_iff₀ hk] at hi
                have hexp := Real.exp_le_exp.mpr hi
                rw [Real.exp_log hS_pos, mul_comm ((u k).1 i)] at hexp
                exact (Finset.single_le_sum
                  (f := fun r' ↦ s r' * Real.exp (α (φ k) * (A r').1 i))
                  (fun r' _ ↦ mul_nonneg (hs0 r') (Real.exp_pos _).le)
                  (Finset.mem_univ r)).trans hexp
              have hs_bound : s r ≤ Real.exp (α (φ k) * ⨅ i : Fin m, (u k).1 i - (A r).1 i) := by
                have hdiv_le : Real.log (s r) / α (φ k) ≤ ⨅ i : Fin m, (u k).1 i - (A r).1 i := by
                  refine le_ciInf fun i ↦ (div_le_iff₀ hk).mpr ?_
                  have hli := Real.log_le_log (mul_pos hsr_pos (Real.exp_pos _)) (hs_le_i i)
                  rw [Real.log_mul hsr_pos.ne' (Real.exp_pos _).ne'] at hli
                  simp_rw [Real.log_exp] at hli
                  linarith
                have hlog : Real.log (s r) ≤ α (φ k) * ⨅ i : Fin m, (u k).1 i - (A r).1 i := by
                  rw [mul_comm]; exact (div_le_iff₀ hk).mp hdiv_le
                calc s r = Real.exp (Real.log (s r)) := (Real.exp_log hsr_pos).symm
                  _ ≤ Real.exp (α (φ k) * ⨅ i : Fin m, (u k).1 i - (A r).1 i) :=
                      Real.exp_le_exp.mpr hlog
              calc s r * Real.exp (α (φ k) * (A r).2 j) ≤
                    Real.exp (α (φ k) * ⨅ i : Fin m, (u k).1 i - (A r).1 i) *
                      Real.exp (α (φ k) * (A r).2 j) :=
                    mul_le_mul_of_nonneg_right hs_bound (Real.exp_pos _).le
                _ = Real.exp (α (φ k) * ((⨅ i : Fin m, (u k).1 i - (A r).1 i) + (A r).2 j)) := by
                    rw [← Real.exp_add, mul_add]
          have hsum_le : ∑ r : Fin l, s r * Real.exp (α (φ k) * (A r).2 j) ≤
              (l : ℝ) * Real.exp (α (φ k) *
                ⨆ r : Fin l, (⨅ i : Fin m, (u k).1 i - (A r).1 i) + (A r).2 j) := by
            calc ∑ r : Fin l, s r * Real.exp (α (φ k) * (A r).2 j) ≤
                  ∑ _r : Fin l, Real.exp (α (φ k) *
                    ⨆ r : Fin l, (⨅ i : Fin m, (u k).1 i - (A r).1 i) + (A r).2 j) :=
                  Finset.sum_le_sum fun r _ ↦ (hterm r).trans (Real.exp_le_exp.mpr
                    (mul_le_mul_of_nonneg_left (le_ciSup (Set.finite_range
                      fun r' : Fin l ↦ (⨅ i : Fin m, (u k).1 i - (A r').1 i) + (A r').2 j).bddAbove
                      r) hk.le))
              _ = _ := by simp
          have hS_pos : 0 < ∑ r : Fin l, s r * Real.exp (α (φ k) * (A r).2 j) := by
            obtain ⟨r₁, hr₁⟩ := hspos
            exact lt_of_lt_of_le (mul_pos hr₁ (Real.exp_pos _)) (Finset.single_le_sum
              (fun r' _ ↦ mul_nonneg (hs0 r') (Real.exp_pos _).le) (Finset.mem_univ r₁))
          have hgej := hge j
          rw [one_div_mul_eq_div, le_div_iff₀ hk] at hgej
          have hlog := hgej.trans (Real.log_le_log hS_pos hsum_le)
          rw [Real.log_mul (Nat.cast_pos.mpr hl).ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
          have hdiv : (u k).2 j ≤ (Real.log (l : ℝ) + α (φ k) *
              ⨆ r : Fin l, (⨅ i : Fin m, (u k).1 i - (A r).1 i) + (A r).2 j) / α (φ k) :=
            (le_div_iff₀ hk).mpr hlog
          calc (u k).2 j ≤ (Real.log (l : ℝ) + α (φ k) *
                ⨆ r : Fin l, (⨅ i : Fin m, (u k).1 i - (A r).1 i) + (A r).2 j) / α (φ k) := hdiv
            _ = (⨆ r : Fin l, (⨅ i : Fin m, (u k).1 i - (A r).1 i) + (A r).2 j) +
                Real.log (l : ℝ) / α (φ k) := by
              rw [add_div, mul_div_cancel_left₀ _ hk.ne', add_comm]
      have hc_real : (x, y) ∈ tropCRSHullMax A := by
        rw [mem_tropCRSHullMax_iff_real_local hl hm]
        intro j
        have hcont_rhs : Continuous (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦
            ⨆ r : Fin l, (⨅ i : Fin m, p.1 i - (A r).1 i) + (A r).2 j) :=
          (continuous_iSup_pos_local hl).comp (continuous_pi fun r ↦
            ((continuous_iInf_pos_local hm).comp (continuous_pi fun i ↦
              ((continuous_apply i).comp continuous_fst).sub continuous_const)).add
              continuous_const)
        have hlhs : Tendsto (fun k ↦ (u k).2 j) atTop (𝓝 (y j)) :=
          ((continuous_apply j).comp continuous_snd).continuousAt.tendsto.comp hu_lim
        have hrhs : Tendsto (fun k ↦ (⨆ r : Fin l, (⨅ i : Fin m, (u k).1 i - (A r).1 i) +
              (A r).2 j) + Real.log (l : ℝ) / α (φ k)) atTop
            (𝓝 ((⨆ r : Fin l, (⨅ i : Fin m, x i - (A r).1 i) + (A r).2 j) + 0)) :=
          (hcont_rhs.continuousAt.tendsto.comp hu_lim).add
            (tendsto_const_nhds.div_atTop (hα.comp hφ.tendsto_atTop))
        simpa using le_of_tendsto_of_tendsto hlhs hrhs (hbound_seq.mono fun k hk ↦ hk j)
      exact mem_tropCRSTechMax_iff.mpr (by
        rw [mem_tropCRSHullMax_local] at hc_real
        exact ⟨hnn.1, hnn.2, hc_real⟩)

/-- Painlevé–Kuratowski convergence of quantized CRS technologies $T_{\mathbb{Q}_{\alpha_r}, C}(A)
\to T_{\mathbb{Q}_{-\infty}, C}(A)$ as $\alpha_r \to -\infty$, for arbitrary finite data $A$. -/
theorem isKuratowskiLimit_quantizedCRSTech_atBot {l m n : ℕ}
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) {α : ℕ → ℝ} (hα : Tendsto α atTop atBot) :
    IsKuratowskiLimit (fun r ↦ quantizedCRSTech (α r) A) (tropCRSTechMin A) := by
  classical
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have h1 : ∀ r, quantizedCRSTech (α r) A = ∅ := fun r ↦ by
      ext ⟨x, y⟩; simp only [mem_quantizedCRSTech_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, _, _, _, ⟨k, _⟩, _⟩; exact Fin.elim0 k
    have h2 : tropCRSTechMin A = ∅ := by
      ext ⟨x, y⟩; simp only [mem_tropCRSTechMin_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, _, _, ⟨k, _⟩, _⟩; exact Fin.elim0 k
    simp_rw [h1, h2]; exact isKuratowskiLimit_empty
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hST : ∀ᶠ r in atTop, nonnegOrthant m ×ˢ nonnegOrthant 0 = quantizedCRSTech (α r) A :=
      (hα.eventually (Iio_mem_atBot 0)).mono fun r hr ↦
        (quantizedCRSTech_eq_nonneg_of_n_zero hl hr A).symm
    rw [tropCRSTechMin_eq_nonneg_of_n_zero hl A]
    exact isKuratowskiLimit_congr hST (by
      rw [isKuratowskiLimit_iff_exists_tendsto_and_subseq]
      exact ⟨fun z hz ↦ ⟨fun _ ↦ z, tendsto_const_nhds, Eventually.of_forall fun _ ↦ hz⟩,
        fun z _ u _ hu hmem ↦ ((isClosed_nonnegOrthant m).prod
          (isClosed_nonnegOrthant 0)).mem_of_tendsto hu (Eventually.of_forall hmem)⟩)
  · have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    rw [isKuratowskiLimit_iff_exists_tendsto_and_subseq]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, y⟩ hxy
      rw [mem_tropCRSTechMin_iff] at hxy
      rcases hxy with ⟨hx, hy, t, ⟨k₀, hk₀⟩, hle, hge⟩
      let s : ℕ → Fin l → ℝ := fun r k ↦
        match t k with | ⊤ => 0 | (c : ℝ) => Real.exp (α r * c) / (l : ℝ)
      have hs0 : ∀ r k, 0 ≤ s r k := fun r k ↦ by
        dsimp only [s]; cases t k using WithTop.recTopCoe <;>
          simp [div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)]
      have hspos : ∀ r, ∃ k, 0 < s r k := fun r ↦ ⟨k₀, by
        cases htk : t k₀ using WithTop.recTopCoe with
        | top => exact absurd htk hk₀
        | coe c => simp [s, htk, div_pos (Real.exp_pos _) (Nat.cast_pos.mpr hl)]⟩
      let u : ℕ → (Fin m → ℝ) × (Fin n → ℝ) := fun r ↦
        (fun i ↦ max (x i) ((1 / α r) * Real.log (∑ k, s r k * Real.exp (α r * (A k).1 i))), y)
      refine ⟨u, ?_, (hα.eventually (Iio_mem_atBot 0)).mono fun r hr ↦ ?_⟩
      · have hlog_le : ∀ᶠ r in atTop, ∀ i,
            max (x i) ((1 / α r) * Real.log (∑ k, s r k * Real.exp (α r * (A k).1 i))) ≤
              x i - Real.log (l : ℝ) / α r :=
          (hα.eventually (Iio_mem_atBot 0)).mono fun r hr i ↦ by
            obtain ⟨k₁, hk₁⟩ := exists_eq_ciInf_of_finite
              (f := fun k ↦ t k + ((A k).1 i : WithTop ℝ))
            have hlei : t k₁ + ((A k₁).1 i : WithTop ℝ) ≤ (x i : WithTop ℝ) := hk₁.trans_le (hle i)
            have htk₁ : t k₁ ≠ ⊤ := fun ht ↦ by simp [ht] at hlei
            lift t k₁ to ℝ using htk₁ with c₁ hc₁
            rw [← WithTop.coe_add, WithTop.coe_le_coe] at hlei
            have hterm_ge : Real.exp (α r * x i) / (l : ℝ) ≤
                ∑ k, s r k * Real.exp (α r * (A k).1 i) := by
              have hterm : Real.exp (α r * x i) / (l : ℝ) ≤
                  s r k₁ * Real.exp (α r * (A k₁).1 i) := by
                dsimp only [s]; simp only [← hc₁, div_mul_eq_mul_div]
                refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
                rw [← Real.exp_add, ← mul_add]
                exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hlei hr.le)
              exact hterm.trans (Finset.single_le_sum
                (f := fun k ↦ s r k * Real.exp (α r * (A k).1 i))
                (fun k _ ↦ mul_nonneg (hs0 r k) (Real.exp_pos _).le) (Finset.mem_univ k₁))
            have hlog_bd : (1 / α r) * Real.log (∑ k, s r k * Real.exp (α r * (A k).1 i)) ≤
                x i - Real.log (l : ℝ) / α r := by
              rw [one_div_mul_eq_div, div_le_iff_of_neg hr]
              have hll := Real.log_le_log (div_pos (Real.exp_pos _) (Nat.cast_pos.mpr hl)) hterm_ge
              rw [Real.log_div (Real.exp_pos _).ne' (Nat.cast_pos.mpr hl).ne', Real.log_exp] at hll
              have : (x i - Real.log (l : ℝ) / α r) * α r = α r * x i - Real.log (l : ℝ) := by
                rw [sub_mul, div_mul_cancel₀ _ hr.ne, mul_comm (x i)]
              linarith
            have hlog_l : 0 ≤ Real.log (l : ℝ) := Real.log_natCast_nonneg l
            exact max_le (le_sub_iff_add_le.mpr (add_le_of_nonpos_right
              (div_nonpos_of_nonneg_of_nonpos hlog_l hr.le))) hlog_bd
        have h1 : Tendsto (fun r ↦ (u r).1) atTop (𝓝 x) := tendsto_pi_nhds.mpr fun i ↦ by
          have ht_div : Tendsto (fun r ↦ x i - Real.log (l : ℝ) / α r) atTop (𝓝 (x i)) := by
            simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atBot hα)
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_div
            (Eventually.of_forall fun r ↦ le_max_left _ _) (hlog_le.mono fun r hr ↦ hr i)
        change Tendsto (fun r ↦ ((u r).1, y)) atTop (𝓝 (x, y))
        rw [nhds_prod_eq]
        exact h1.prodMk tendsto_const_nhds
      · rw [mem_quantizedCRSTech_iff]
        refine ⟨fun i ↦ le_max_of_le_left (hx i), hy, s r, hs0 r, hspos r,
          fun i ↦ le_max_right _ _, fun j ↦ ?_⟩
        have hterm_le : ∀ k, s r k * Real.exp (α r * (A k).2 j) ≤
            Real.exp (α r * y j) / (l : ℝ) := fun k ↦ by
          dsimp only [s]
          cases htk : t k using WithTop.recTopCoe with
          | top => simp only [zero_mul]; exact div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)
          | coe c =>
            have hcj := (hge j).trans (ciInf_le (Set.finite_range
              fun k' ↦ t k' + ((A k').2 j : WithTop ℝ)).bddBelow k)
            rw [htk, ← WithTop.coe_add, WithTop.coe_le_coe] at hcj
            simp only [div_mul_eq_mul_div]
            refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
            rw [← Real.exp_add, ← mul_add]
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hcj hr.le)
        have hsum_le : ∑ k, s r k * Real.exp (α r * (A k).2 j) ≤ Real.exp (α r * y j) := by
          calc ∑ k : Fin l, s r k * Real.exp (α r * (A k).2 j) ≤
                ∑ _k : Fin l, Real.exp (α r * y j) / (l : ℝ) :=
                  Finset.sum_le_sum fun k _ ↦ hterm_le k
            _ = (l : ℝ) * (Real.exp (α r * y j) / (l : ℝ)) := by simp
            _ = Real.exp (α r * y j) := mul_div_cancel₀ _ (Nat.cast_pos.mpr hl).ne'
        have hsum_pos : 0 < ∑ k, s r k * Real.exp (α r * (A k).2 j) := by
          obtain ⟨k₁, hk₁⟩ := hspos r
          exact lt_of_lt_of_le (mul_pos hk₁ (Real.exp_pos _))
            (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hs0 r k) (Real.exp_pos _).le)
              (Finset.mem_univ k₁))
        rw [one_div_mul_eq_div, le_div_iff_of_neg hr, mul_comm (y j)]
        exact (Real.log_le_log hsum_pos hsum_le).trans_eq (Real.log_exp (α r * y j))
    · rintro ⟨x, y⟩ φ u hφ hu_lim hu_mem
      have hnn : x ∈ nonnegOrthant m ∧ y ∈ nonnegOrthant n :=
        ((isClosed_nonnegOrthant m).prod (isClosed_nonnegOrthant n)).mem_of_tendsto hu_lim
          (Eventually.of_forall fun k ↦
            let h := mem_quantizedCRSTech_iff.mp (hu_mem k); ⟨h.1, h.2.1⟩)
      have hbound_seq : ∀ᶠ k in atTop, ∀ i : Fin m,
          (⨅ r : Fin l, (⨆ j : Fin n, (u k).2 j - (A r).2 j) + (A r).1 i) +
            Real.log (l : ℝ) / α (φ k) ≤ (u k).1 i := (hφ.tendsto_atTop.eventually
        (hα.eventually (Iio_mem_atBot 0))).mono fun k hk i ↦ by
          obtain ⟨_, _, s, hs0, hspos, hle, hge⟩ := mem_quantizedCRSTech_iff.mp (hu_mem k)
          have hterm : ∀ r : Fin l, s r * Real.exp (α (φ k) * (A r).1 i) ≤
              Real.exp (α (φ k) * ((⨆ j : Fin n, (u k).2 j - (A r).2 j) + (A r).1 i)) :=
            fun r ↦ by
            rcases eq_or_lt_of_le (hs0 r) with hsr0 | hsr_pos
            · simpa [← hsr0] using (Real.exp_pos _).le
            · have hs_le_j : ∀ j : Fin n, s r * Real.exp (α (φ k) * (A r).2 j) ≤
                  Real.exp (α (φ k) * (u k).2 j) := fun j ↦ by
                have hj := hge j
                have hS_pos : 0 < ∑ r', s r' * Real.exp (α (φ k) * (A r').2 j) := by
                  obtain ⟨r₁, hr₁⟩ := hspos
                  exact lt_of_lt_of_le (mul_pos hr₁ (Real.exp_pos _)) (Finset.single_le_sum
                    (fun r' _ ↦ mul_nonneg (hs0 r') (Real.exp_pos _).le) (Finset.mem_univ r₁))
                rw [one_div_mul_eq_div, le_div_iff_of_neg hk] at hj
                have hexp := Real.exp_le_exp.mpr hj
                rw [Real.exp_log hS_pos, mul_comm ((u k).2 j)] at hexp
                exact (Finset.single_le_sum
                  (f := fun r' ↦ s r' * Real.exp (α (φ k) * (A r').2 j))
                  (fun r' _ ↦ mul_nonneg (hs0 r') (Real.exp_pos _).le)
                  (Finset.mem_univ r)).trans hexp
              have hs_bound : s r ≤
                  Real.exp (α (φ k) * ⨆ j : Fin n, (u k).2 j - (A r).2 j) := by
                have hdiv_ge : (⨆ j : Fin n, (u k).2 j - (A r).2 j) ≤
                    Real.log (s r) / α (φ k) := by
                  refine ciSup_le fun j ↦ (le_div_iff_of_neg hk).mpr ?_
                  have hlj := Real.log_le_log (mul_pos hsr_pos (Real.exp_pos _)) (hs_le_j j)
                  rw [Real.log_mul hsr_pos.ne' (Real.exp_pos _).ne'] at hlj
                  simp_rw [Real.log_exp] at hlj
                  linarith
                have hlog : Real.log (s r) ≤ α (φ k) * ⨆ j : Fin n, (u k).2 j - (A r).2 j := by
                  rw [mul_comm]; exact (le_div_iff_of_neg hk).mp hdiv_ge
                calc s r = Real.exp (Real.log (s r)) := (Real.exp_log hsr_pos).symm
                  _ ≤ Real.exp (α (φ k) * ⨆ j : Fin n, (u k).2 j - (A r).2 j) :=
                      Real.exp_le_exp.mpr hlog
              calc s r * Real.exp (α (φ k) * (A r).1 i) ≤
                    Real.exp (α (φ k) * ⨆ j : Fin n, (u k).2 j - (A r).2 j) *
                      Real.exp (α (φ k) * (A r).1 i) :=
                    mul_le_mul_of_nonneg_right hs_bound (Real.exp_pos _).le
                _ = Real.exp (α (φ k) * ((⨆ j : Fin n, (u k).2 j - (A r).2 j) + (A r).1 i)) := by
                    rw [← Real.exp_add, mul_add]
          have hsum_le : ∑ r : Fin l, s r * Real.exp (α (φ k) * (A r).1 i) ≤
              (l : ℝ) * Real.exp (α (φ k) *
                ⨅ r : Fin l, (⨆ j : Fin n, (u k).2 j - (A r).2 j) + (A r).1 i) := by
            calc ∑ r : Fin l, s r * Real.exp (α (φ k) * (A r).1 i) ≤
                  ∑ _r : Fin l, Real.exp (α (φ k) *
                    ⨅ r : Fin l, (⨆ j : Fin n, (u k).2 j - (A r).2 j) + (A r).1 i) :=
                  Finset.sum_le_sum fun r _ ↦ (hterm r).trans (Real.exp_le_exp.mpr
                    (mul_le_mul_of_nonpos_left (ciInf_le (Set.finite_range
                      fun r' : Fin l ↦ (⨆ j : Fin n, (u k).2 j - (A r').2 j) + (A r').1 i).bddBelow
                      r) hk.le))
              _ = _ := by simp
          have hS_pos : 0 < ∑ r : Fin l, s r * Real.exp (α (φ k) * (A r).1 i) := by
            obtain ⟨r₁, hr₁⟩ := hspos
            exact lt_of_lt_of_le (mul_pos hr₁ (Real.exp_pos _)) (Finset.single_le_sum
              (fun r' _ ↦ mul_nonneg (hs0 r') (Real.exp_pos _).le) (Finset.mem_univ r₁))
          have hlei := hle i
          rw [one_div_mul_eq_div, div_le_iff_of_neg hk] at hlei
          have hlog := hlei.trans (Real.log_le_log hS_pos hsum_le)
          rw [Real.log_mul (Nat.cast_pos.mpr hl).ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
          have hdiv : (Real.log (l : ℝ) + α (φ k) *
              ⨅ r : Fin l, (⨆ j : Fin n, (u k).2 j - (A r).2 j) + (A r).1 i) / α (φ k) ≤
              (u k).1 i := (div_le_iff_of_neg hk).mpr hlog
          calc (⨅ r : Fin l, (⨆ j : Fin n, (u k).2 j - (A r).2 j) + (A r).1 i) +
                Real.log (l : ℝ) / α (φ k)
              = (Real.log (l : ℝ) + α (φ k) *
                  ⨅ r : Fin l, (⨆ j : Fin n, (u k).2 j - (A r).2 j) + (A r).1 i) / α (φ k) := by
                  rw [add_div, mul_div_cancel_left₀ _ hk.ne, add_comm]
            _ ≤ (u k).1 i := hdiv
      have hc_real : (x, y) ∈ tropCRSHullMin A := by
        rw [mem_tropCRSHullMin_iff_real_local hl hn]
        intro i
        have hcont_lhs : Continuous (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦
            ⨅ r : Fin l, (⨆ j : Fin n, p.2 j - (A r).2 j) + (A r).1 i) :=
          (continuous_iInf_pos_local hl).comp (continuous_pi fun r ↦
            ((continuous_iSup_pos_local hn).comp (continuous_pi fun j ↦
              ((continuous_apply j).comp continuous_snd).sub continuous_const)).add
              continuous_const)
        have hlhs : Tendsto (fun k ↦ (⨅ r : Fin l, (⨆ j : Fin n, (u k).2 j - (A r).2 j) +
              (A r).1 i) + Real.log (l : ℝ) / α (φ k)) atTop
            (𝓝 ((⨅ r : Fin l, (⨆ j : Fin n, y j - (A r).2 j) + (A r).1 i) + 0)) :=
          (hcont_lhs.continuousAt.tendsto.comp hu_lim).add
            (tendsto_const_nhds.div_atBot (hα.comp hφ.tendsto_atTop))
        have hrhs : Tendsto (fun k ↦ (u k).1 i) atTop (𝓝 (x i)) :=
          ((continuous_apply i).comp continuous_fst).continuousAt.tendsto.comp hu_lim
        simpa using le_of_tendsto_of_tendsto hlhs hrhs (hbound_seq.mono fun k hk ↦ hk i)
      exact mem_tropCRSTechMin_iff.mpr (by
        rw [mem_tropCRSHullMin_local] at hc_real
        exact ⟨hnn.1, hnn.2, hc_real⟩)

end KuratowskiConvergence
end Papers.arxiv_2408_08130
