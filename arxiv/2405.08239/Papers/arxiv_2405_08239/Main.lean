module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Bjarne Schülke, "Hypergraphs
   Accumulate", arXiv:2405.08239, https://arxiv.org/abs/2405.08239, DOI:
   https://doi.org/10.1093/imrn/rnae289. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08239.PartThree

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Main Theorems: *Hypergraphs Accumulate*

Top-level formalization of Theorems 1.1, 1.2, and 2.1 of David Conlon and Bjarne Schülke,
*Hypergraphs Accumulate* (`arXiv:2405.08239`, *International Mathematics Research Notices*, 2025):

1. **Theorem 2.1 (`thm_supersaturation`)**: Erdős–Simonovits quantitative supersaturation,
   uniform blow-up invariance $\pi(B(F, t)) = \pi(F)$, homomorphic-quotient invariance
   $\pi(\mathcal{F}_{\mathrm{hom}}(F)) = \pi(F)$, and linear-size one-vertex blow-up
   supersaturation $B_v(F, \lceil \varepsilon n \rceil)$.
2. **Theorem 1.2 (`thm_main`)**: For every integer $k \ge 3$, $\alpha^{(k)} \in [0, 1)$ admits:
   - a strictly increasing sequence of $k$-graphs $\{F_n\}_{n \in \mathbb{N}}$ with
     $\lim_{n \to \infty} \pi(F_n) = \alpha^{(k)}$ and $\pi(F_n) < \alpha^{(k)}$ for all
     $n \in \mathbb{N}$;
   - for every $\varepsilon > 0$, a $k$-graph $G_\varepsilon$ satisfying
     $\alpha^{(k)} \le \pi(G_\varepsilon) \le \alpha^{(k)} + \varepsilon$, with
     $\pi(\{G_{1/(n + 1)}\}_{n \in \mathbb{N}}) = \alpha^{(k)}$;
   - $\alpha^{(k)} \le \frac{k - 2}{k - 1}$ and $\alpha^{(3)} = 1 / 2$.
3. **Theorem 1.1 (`thm_mainshort`)**: For every integer $k \ge 3$, the set $\Pi^{(k)}$
   (`turanDensitySpectrum k`) of Turán densities of single $k$-uniform hypergraphs has an
   accumulation point (`AccPt`) in $[0, 1)$, and $1 / 2$ is an accumulation point of $\Pi^{(3)}$.

## Main declarations

- `Papers.arxiv_2405_08239.thm_supersaturation`
- `Papers.arxiv_2405_08239.thm_main`
- `Papers.arxiv_2405_08239.thm_mainshort`

## Source correspondence

- `main.tex` (Section 1, lines 547–564; Section 2, lines 573–581):
  Theorem 1.1, Theorem 1.2, and Theorem 2.1.

## Formalization Notes

None.
-/

public section

open Finset Filter Topology TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2405_08239

/-! ### 1. Theorem 2.1 (Supersaturation) -/

/-- **Theorem 2.1**: Hypergraph supersaturation and invariance
properties for every $k$-uniform hypergraph $F$:
1. Erdős–Simonovits quantitative supersaturation (`exists_supersaturation_single`);
2. uniform $t$-blow-up invariance $\pi(B(F, t)) = \pi(F)$ for all $t \ge 1$
   (`singleTuranDensity_uniformBlowup`);
3. homomorphic-quotient family invariance $\pi(\mathcal{F}_{\mathrm{hom}}(F)) = \pi(F)$
   (`homTuranDensity_eq_singleTuranDensity`);
4. linear-size single-vertex blow-up supersaturation $B_v(F, \lceil \varepsilon n \rceil)$
   (`exists_embeds_blowupVertex_ceil`). -/
theorem thm_supersaturation.{u} {k : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (F : UniformHypergraph k U) :
    (∀ {δ : ℝ}, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ,
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph k V),
        n₀ ≤ Fintype.card V →
        (singleTuranDensity F + δ) * ((Fintype.card V).choose k : ℝ) ≤ (#H.edges : ℝ) →
        ε * (Fintype.card V : ℝ) ^ Fintype.card U ≤ (#(F.copiesIn H) : ℝ)) ∧
    (∀ {t : ℕ}, 1 ≤ t → singleTuranDensity (F.uniformBlowup t) = singleTuranDensity F) ∧
    (turanDensity k (homQuotientFamily F) = singleTuranDensity F) ∧
    (∀ {δ : ℝ}, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ,
      ∀ (v : U) {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph k V),
        n₀ ≤ Fintype.card V →
        (singleTuranDensity F + δ) * ((Fintype.card V).choose k : ℝ) ≤ (#H.edges : ℝ) →
        (F.blowupVertex v ⌈ε * (Fintype.card V : ℝ)⌉₊).Embeds H) :=
  ⟨fun hδ ↦ by
      rcases exists_supersaturation_single.{u} F hδ with ⟨ε, hε, n₀, hsup⟩
      exact ⟨ε, hε, n₀, fun H hn hE ↦ (hsup H hn hE).1⟩,
   fun ht ↦ singleTuranDensity_uniformBlowup F ht,
   homTuranDensity_def F ▸ homTuranDensity_eq_singleTuranDensity F,
   fun hδ ↦ exists_embeds_blowupVertex_ceil.{u} F hδ⟩

/-! ### 2. Theorem 1.2 and Theorem 1.1 -/

/-- Canonical representation of a finite $k$-uniform hypergraph on `Fintype.card U` vertices. -/
private noncomputable def toFinHypergraph {k : ℕ} {U : Type*} [Fintype U]
    (F : UniformHypergraph k U) : Σ m : ℕ, UniformHypergraph k (Fin m) :=
  ⟨Fintype.card U, F.mapEquiv (Fintype.equivFin U)⟩

private lemma singleTuranDensity_toFinHypergraph {k : ℕ} {U : Type*} [Fintype U]
    (F : UniformHypergraph k U) :
    singleTuranDensity (toFinHypergraph F).2 = singleTuranDensity F :=
  singleTuranDensity_congr (isIso_iff.mpr ⟨(F.isoMapEquiv (Fintype.equivFin U)).symm⟩)

private lemma turanDensity_le_of_forall_isFree {k : ℕ}
    {ℱ₁ ℱ₂ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))}
    (hfree : ∀ {m : ℕ} {H : UniformHypergraph k (Fin m)}, H.IsFree ℱ₂ → H.IsFree ℱ₁) :
    turanDensity k ℱ₂ ≤ turanDensity k ℱ₁ := by
  rw [turanDensity_def k ℱ₁]
  refine le_csInf ⟨_, Set.mem_image_of_mem _ (Set.mem_Ici.mpr le_rfl)⟩ fun _ ⟨m, hkm, h⟩ ↦ h ▸ ?_
  have hnum_le : turanNumber k ℱ₂ m ≤ turanNumber k ℱ₁ m := by
    rw [turanNumber_def, turanNumber_def]
    exact Finset.sup_mono fun _ hG ↦
      mem_freeHypergraphs_iff.mpr (hfree (mem_freeHypergraphs_iff.mp hG))
  exact (turanDensity_le_turanNumber_div_choose ℱ₂ hkm).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast hnum_le) (by positivity))

/-- **Theorem 1.2**: For every integer $k \ge 3$, there exists
$\alpha^{(k)} \in [0, 1)$ (specifically `alpha (by omega : 1 ≤ k)`) such that:
1. There is a sequence of finite $k$-graphs $\{F_n\}_{n \in \mathbb{N}}$ with
   $\lim_{n \to \infty} \pi(F_n) = \alpha^{(k)}$ and $\pi(F_n) < \alpha^{(k)}$ for all
   $n \in \mathbb{N}$.
2. For every $\varepsilon > 0$, there is a finite $k$-graph $G_\varepsilon$ with
   $\alpha^{(k)} \le \pi(G_\varepsilon) \le \alpha^{(k)} + \varepsilon$; in particular, the
   sequence $G_{1/(n + 1)}$ satisfies $\pi(\{G_{1/(n + 1)}\}_{n \in \mathbb{N}}) = \alpha^{(k)}$.
3. $\alpha^{(k)} \le \frac{k - 2}{k - 1}$, and when $k = 3$, $\alpha^{(3)} = 1 / 2$. -/
theorem thm_main {k : ℕ} (hk : 3 ≤ k) :
    ∃ α₀ ∈ Set.Ico (0 : ℝ) 1,
      (∃ F : ℕ → Σ m : ℕ, UniformHypergraph k (Fin m),
        Tendsto (fun n : ℕ ↦ singleTuranDensity (F n).2) atTop (nhds α₀) ∧
        ∀ n : ℕ, singleTuranDensity (F n).2 < α₀) ∧
      (∃ G : {ε : ℝ // 0 < ε} → Σ m : ℕ, UniformHypergraph k (Fin m),
        (∀ ε : {ε : ℝ // 0 < ε},
          α₀ ≤ singleTuranDensity (G ε).2 ∧ singleTuranDensity (G ε).2 ≤ α₀ + ε.1) ∧
        turanDensity k
          (Set.range fun n : ℕ ↦ G ⟨1 / ((n : ℝ) + 1), by positivity⟩) = α₀) ∧
      (α₀ ≤ ((k : ℝ) - 2) / ((k : ℝ) - 1) ∧ (k = 3 → α₀ = 1 / 2)) := by
  have hk1 : 1 ≤ k := by omega
  let α₀ : ℝ := alpha hk1
  have hα₀_mem : α₀ ∈ Set.Ico (0 : ℝ) 1 := ⟨(alpha_pos hk).le, alpha_lt_one hk⟩
  -- Part (1): `F n = L^{(k)}_{n + 1}` represented on `Fin (Fintype.card _)`.
  let F : ℕ → Σ m : ℕ, UniformHypergraph k (Fin m) := fun n ↦
    toFinHypergraph (ladder hk1 (n + 1))
  have hF_dens : ∀ n : ℕ, singleTuranDensity (F n).2 = singleTuranDensity (ladder hk1 (n + 1)) :=
    fun n ↦ singleTuranDensity_toFinHypergraph _
  have hF_tendsto : Tendsto (fun n : ℕ ↦ singleTuranDensity (F n).2) atTop (nhds α₀) := by
    simp_rw [hF_dens]
    exact tendsto_singleTuranDensity_ladder_alpha hk
  have hF_lt : ∀ n : ℕ, singleTuranDensity (F n).2 < α₀ := fun n ↦ by
    rw [hF_dens]
    exact singleTuranDensity_ladder_lt_alpha hk n
  -- Part (2): `G ε = Z^{(k)}_{M(ε)}` from `singleTuranDensity_zycle_le_alpha_add`.
  let G : {ε : ℝ // 0 < ε} → Σ m : ℕ, UniformHypergraph k (Fin m) := fun ε ↦
    let h := singleTuranDensity_zycle_le_alpha_add hk ε.2
    toFinHypergraph (zycle hk1 h.choose_spec.choose)
  have hG_bounds : ∀ ε : {ε : ℝ // 0 < ε},
      α₀ ≤ singleTuranDensity (G ε).2 ∧ singleTuranDensity (G ε).2 ≤ α₀ + ε.1 := by
    intro ε
    let h := singleTuranDensity_zycle_le_alpha_add hk ε.2
    have hdens : singleTuranDensity (G ε).2 =
        singleTuranDensity (zycle hk1 h.choose_spec.choose) :=
      singleTuranDensity_toFinHypergraph _
    rw [hdens]
    exact ⟨alpha_le_singleTuranDensity_zycle hk h.choose_spec.choose, h.choose_spec.choose_spec⟩
  let G_seq : ℕ → Σ m : ℕ, UniformHypergraph k (Fin m) := fun n ↦
    G ⟨1 / ((n : ℝ) + 1), by positivity⟩
  have hG_seq_turan : turanDensity k (Set.range G_seq) = α₀ := by
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      rcases exists_nat_one_div_lt hδ with ⟨n, hn⟩
      have hfam_le : turanDensity k (Set.range G_seq) ≤ singleTuranDensity (G_seq n).2 := by
        rw [singleTuranDensity_def]
        refine turanDensity_le_of_forall_isFree fun hHfree ↦ ?_
        rw [isFree_singletonFamily_iff]
        exact fun hemb ↦ (isFree_iff.mp hHfree) (G_seq n) ⟨n, rfl⟩ hemb
      have hGn_le := (hG_bounds ⟨1 / ((n : ℝ) + 1), by positivity⟩).2
      have hinv : (1 : ℝ) / ((n : ℝ) + 1) < δ := by simpa using hn
      linarith
    · -- Since every `G_seq n` is isomorphic to some zycle `Z^{(k)}_M` (`M ≥ 2`),
      -- `zycleFamily hk1`-freeness implies `(Set.range G_seq)`-freeness.
      dsimp only [α₀]
      rw [← turanDensity_zycleFamily_eq_alpha hk]
      refine turanDensity_le_of_forall_isFree fun {m} {H} hHfree ↦ ?_
      rw [isFree_iff] at hHfree ⊢
      rintro _ ⟨n, rfl⟩ hemb
      let ε_n : {ε : ℝ // 0 < ε} := ⟨1 / ((n : ℝ) + 1), by positivity⟩
      let h := singleTuranDensity_zycle_le_alpha_add hk ε_n.2
      let M := h.choose
      let hM := h.choose_spec.choose
      have hZ_mem : toFinHypergraph (zycle hk1 hM) ∈ zycleFamily hk1 := by
        rw [zycleFamily_def]
        refine ⟨M, hM, ?_⟩
        rw [singletonFamily_def]
        exact ⟨rfl, isIso_iff.mpr ⟨(zycle hk1 hM).isoMapEquiv (Fintype.equivFin _)⟩⟩
      exact hHfree (toFinHypergraph (zycle hk1 hM)) hZ_mem hemb
  -- Part (3): `α₀ ≤ (k - 2) / (k - 1)` and `k = 3 → α₀ = 1 / 2`.
  refine ⟨α₀, hα₀_mem, ⟨F, hF_tendsto, hF_lt⟩, ⟨G, hG_bounds, hG_seq_turan⟩,
    alpha_le_div hk, ?_⟩
  rintro rfl
  exact alpha_three_eq_half

/-- **Theorem 1.1**: For every integer $k \ge 3$, the set $\Pi^{(k)}$
(`turanDensitySpectrum k`) of Turán densities of single $k$-uniform hypergraphs has an
accumulation point in $[0, 1)$. Moreover, $1 / 2$ is an accumulation point for $\Pi^{(3)}$. -/
theorem thm_mainshort {k : ℕ} (hk : 3 ≤ k) :
    (∃ x ∈ Set.Ico (0 : ℝ) 1, AccPt x (𝓟 (turanDensitySpectrum k))) ∧
    AccPt ((1 : ℝ) / 2) (𝓟 (turanDensitySpectrum 3)) := by
  have h_of_main : ∀ {r : ℕ} (hr : 3 ≤ r),
      ∃ x ∈ Set.Ico (0 : ℝ) 1,
        AccPt x (𝓟 (turanDensitySpectrum r)) ∧ (r = 3 → x = 1 / 2) := by
    intro r hr
    rcases thm_main hr with ⟨α₀, hα₀_mem, ⟨F, hF_tendsto, hF_lt⟩, _, _, h3⟩
    refine ⟨α₀, hα₀_mem, ?_, h3⟩
    rw [accPt_iff_nhds]
    intro U hU
    rcases (Filter.tendsto_atTop'.mp hF_tendsto U hU) with ⟨n, hn⟩
    exact ⟨singleTuranDensity (F n).2,
      ⟨hn n (le_refl n), singleTuranDensity_mem_turanDensitySpectrum (F n).2⟩,
      ne_of_lt (hF_lt n)⟩
  rcases h_of_main hk with ⟨x, hx_mem, hx_acc, _⟩
  rcases h_of_main (by omega : 3 ≤ 3) with ⟨x₃, _, hx₃_acc, hx₃_eq⟩
  exact ⟨⟨x, hx_mem, hx_acc⟩, hx₃_eq rfl ▸ hx₃_acc⟩

end Papers.arxiv_2405_08239
