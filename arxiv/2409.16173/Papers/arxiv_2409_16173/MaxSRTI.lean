module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, "Extending Stable and
   Popular Matching Algorithms from Bipartite to Arbitrary Instances", arXiv:2409.16173,
   https://arxiv.org/abs/2409.16173. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16173.Defs
public import Papers.arxiv_2409_16173.HalfIntegrality
public import Papers.arxiv_2409_16173.DoubleCover
public import Papers.arxiv_2409_16173.TanAlgorithm

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 3.1 & 3.1.1: 3/2-Approximation for `Max-γ-fSRTI` and `Max-fSRTI`

Formalizes Sections 3.1 and 3.1.1 of Gergely Csáji, *Extending Stable and Popular Matching
Algorithms from Bipartite to Arbitrary Instances* (`arXiv:2409.16173`):

- **Section 3.1 (`Max-γ-fSRTI`, `main.tex:336-404`)**:
  - `gammaCopyInstance`: 4-copy parallel strict roommates instance (`e^1, e^2, e^3, e^4` with
    roles `a, b, c, d`, `c ≻ b ≻ a` on value ties, `d` strictly last).
  - `gammaCopy_projection_isGammaStable` (Theorem 1 Claim 1, `main.tex:377-383`).
  - `claim_maxsrti_approx_halfMatching` (Theorem 1 Claim 2, `claim:maxsrti`, `main.tex:385-402`).
  - `thm_maxsrti_of_stable` & `thm_maxsrti` (**Theorem 1**, `thm:maxsrti`, `main.tex:370-372`).
  - `lemma1_exists_optimal_halfMatching_gammaStable_unconditional` (**Lemma 1**, `main.tex:353-355`,
    discharging the existence hypothesis unconditionally via Theorem 1).
- **Section 3.1.1 (`Max-fSRTI`, `main.tex:406-444`)**:
  - `weakCopyInstance`: 3-copy parallel strict roommates instance (`e^i, e^0, e^j` with roles
    best/middle/worst, `e^i ≻ e^0` on value ties, `e^j` strictly last).
  - `weakCopy_projection_isWeaklyStable` (Theorem 2 Claim 1, `main.tex:421-427`).
  - `claim_maxsrtisimple_approx_halfMatching` (Theorem 2 Claim 2, `main.tex:429-443`).
  - `thm_maxsrtisimple_of_stable` & `thm_maxsrtisimple` (**Theorem 2**, `thm:maxsrtisimple`,
    `main.tex:414-416`).
-/

public section

namespace Papers.arxiv_2409_16173

open Combinatorics

universe u v

/-! ### Section 3.1: Maximum Size `γ`-Stable Fractional-Matching (`Max-γ-fSRTI`) -/

section MaxGammaSRTI

variable {V : Type u} {E : Type v}

/-- Role `0 = a` (best), `1 = b` (second), `2 = c` (third), `3 = d` (worst) of parallel copy
`(e, k)` from the viewpoint of vertex `v`, given an orientation `orient : E → V` selecting one
endpoint of each edge (`main.tex:344-345`). -/
noncomputable def gammaRole (orient : E → V) (v : V) (e : E) (k : Fin 4) : Fin 4 := by
  classical
  exact if v = orient e then k else ⟨3 - k.val, by omega⟩

theorem gammaRole_of_eq (orient : E → V) {v : V} {e : E} (hv : v = orient e) (k : Fin 4) :
    gammaRole orient v e k = k := by
  classical simp [gammaRole, hv]

theorem gammaRole_of_ne (orient : E → V) {v : V} {e : E} (hv : v ≠ orient e) (k : Fin 4) :
    (gammaRole orient v e k).val = 3 - k.val := by
  classical simp [gammaRole, hv]

theorem gammaRole_sum_eq_three {G : Multigraph V E} (hG : G.IsLoopless)
    {orient : E → V} (horient : ∀ e, G.Inc e (orient e))
    {e : E} {u w : V} (hlink : G.IsLink e u w) (k : Fin 4) :
    (gammaRole orient u e k).val + (gammaRole orient w e k).val = 3 := by
  classical
  have huw : u ≠ w := hG.ne_of_isLink hlink
  have hmem : orient e ∈ G.ends e := (Multigraph.inc_iff G).mp (horient e)
  rw [hlink.ends_eq, Sym2.mem_iff] at hmem
  rcases hmem with h1 | h2
  · have hwn : w ≠ orient e := fun h => huw (h1.symm.trans h.symm)
    simp only [gammaRole, h1.symm, ↓reduceIte, hwn]
    omega
  · have hun : u ≠ orient e := fun h => huw (h.trans h2)
    simp only [gammaRole, h2.symm, ↓reduceIte, hun]
    omega

theorem exists_gammaCopy_with_role {G : Multigraph V E} (hG : G.IsLoopless)
    {orient : E → V} (horient : ∀ e, G.Inc e (orient e))
    {e : E} {u w : V} (hlink : G.IsLink e u w) (r : Fin 4) :
    ∃ k : Fin 4, gammaRole orient u e k = r ∧ (gammaRole orient w e k).val = 3 - r.val := by
  classical
  let k : Fin 4 := if u = orient e then r else ⟨3 - r.val, by omega⟩
  have hu : gammaRole orient u e k = r := by
    dsimp only [gammaRole, k]
    by_cases h : u = orient e
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]; apply Fin.ext; dsimp only; omega
  have hsum := gammaRole_sum_eq_three hG horient hlink k
  rw [hu] at hsum
  exact ⟨k, hu, by omega⟩

private theorem gammaRole_inj (orient : E → V) (v : V) (e : E) :
    Function.Injective (gammaRole orient v e) := by
  classical
  intro k₁ k₂ h
  dsimp only [gammaRole] at h
  by_cases hv : v = orient e
  · simpa only [hv, ↓reduceIte] using h
  · simp only [hv, ↓reduceIte, Fin.mk.injEq] at h
    exact Fin.ext (by omega)

/-- Tier (`0` for `d`, `1` for `a, b, c`) of a `Max-γ-fSRTI` copy at vertex `v`. -/
noncomputable def gammaTier (orient : E → V) (v : V) (c : E × Fin 4) : ℕ :=
  if gammaRole orient v c.1 c.2 = 3 then 0 else 1

theorem gammaTier_eq_ite (orient : E → V) (v : V) (c : E × Fin 4) :
    gammaTier orient v c = if (gammaRole orient v c.1 c.2).val = 3 then 0 else 1 := by
  unfold gammaTier
  have hiff : gammaRole orient v c.1 c.2 = 3 ↔ (gammaRole orient v c.1 c.2).val = 3 :=
    ⟨fun h => by rw [h]; rfl, fun h => Fin.ext h⟩
  simp only [hiff]

/-- Adjusted valuation `p_v(a(e)) = p_v(e)`, `p_v(b(e)) = p_v(e) - γ`, `p_v(c(e)) = p_v(e) - δ`,
`p_v(d(e)) = p_v(e)` (`main.tex:349`). -/
noncomputable def gammaVal (I : GammaRoommatesInstance V E) (orient : E → V)
    (v : V) (c : E × Fin 4) : ℝ :=
  match gammaRole orient v c.1 c.2 with
  | 0 => I.pref v c.1
  | 1 => I.pref v c.1 - I.gamma v c.1
  | 2 => I.pref v c.1 - I.delta v c.1
  | 3 => I.pref v c.1

theorem gammaVal_eq_ite (I : GammaRoommatesInstance V E) (orient : E → V)
    (v : V) (c : E × Fin 4) :
    gammaVal I orient v c =
      if (gammaRole orient v c.1 c.2).val = 1 then I.pref v c.1 - I.gamma v c.1
      else if (gammaRole orient v c.1 c.2).val = 2 then I.pref v c.1 - I.delta v c.1
      else I.pref v c.1 := by
  unfold gammaVal
  cases hr : gammaRole orient v c.1 c.2 with | mk val hlt =>
  have : val = 0 ∨ val = 1 ∨ val = 2 ∨ val = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp

/-- Strict lexicographic preference order on `E × Fin 4` at vertex `v` (`main.tex:347-349`):
`(tier, gammaVal, role.val, eIdx)`, where `d` is tier `0`, `{a,b,c}` is tier `1`, and ties within
tier `1` rank `c` (`2`) above `b` (`1`) above `a` (`0`). -/
@[expose] def gammaCopyLt (I : GammaRoommatesInstance V E) (orient : E → V) (eIdx : E → ℕ)
    (v : V) (c₁ c₂ : E × Fin 4) : Prop :=
  gammaTier orient v c₁ < gammaTier orient v c₂ ∨
  (gammaTier orient v c₁ = gammaTier orient v c₂ ∧
    (gammaVal I orient v c₁ < gammaVal I orient v c₂ ∨
    (gammaVal I orient v c₁ = gammaVal I orient v c₂ ∧
      ((gammaRole orient v c₁.1 c₁.2).val < (gammaRole orient v c₂.1 c₂.2).val ∨
      ((gammaRole orient v c₁.1 c₁.2).val = (gammaRole orient v c₂.1 c₂.2).val ∧
        eIdx c₁.1 < eIdx c₂.1)))))

/-- Lexicographic characterization of `gammaCopyLt`. -/
theorem gammaCopyLt_iff (I : GammaRoommatesInstance V E) (orient : E → V) (eIdx : E → ℕ)
    (v : V) (c₁ c₂ : E × Fin 4) :
    gammaCopyLt I orient eIdx v c₁ c₂ ↔
      gammaTier orient v c₁ < gammaTier orient v c₂ ∨
      (gammaTier orient v c₁ = gammaTier orient v c₂ ∧
        (gammaVal I orient v c₁ < gammaVal I orient v c₂ ∨
        (gammaVal I orient v c₁ = gammaVal I orient v c₂ ∧
          ((gammaRole orient v c₁.1 c₁.2).val < (gammaRole orient v c₂.1 c₂.2).val ∨
          ((gammaRole orient v c₁.1 c₁.2).val = (gammaRole orient v c₂.1 c₂.2).val ∧
            eIdx c₁.1 < eIdx c₂.1))))) := by rfl

private lemma gammaCopyLt_irrefl (I : GammaRoommatesInstance V E) (orient : E → V) (eIdx : E → ℕ)
    (v : V) (c : E × Fin 4) : ¬ gammaCopyLt I orient eIdx v c c := by
  unfold gammaCopyLt
  rintro (h | ⟨_, h | ⟨_, h | ⟨_, h⟩⟩⟩) <;> exact lt_irrefl _ h

private lemma gammaCopyLt_trans (I : GammaRoommatesInstance V E) (orient : E → V) (eIdx : E → ℕ)
    (v : V) (c₁ c₂ c₃ : E × Fin 4)
    (h12 : gammaCopyLt I orient eIdx v c₁ c₂) (h23 : gammaCopyLt I orient eIdx v c₂ c₃) :
    gammaCopyLt I orient eIdx v c₁ c₃ := by
  unfold gammaCopyLt at h12 h23 ⊢
  rcases h12 with t12 | ⟨t12, v12 | ⟨v12, r12 | ⟨r12, e12⟩⟩⟩ <;>
    rcases h23 with t23 | ⟨t23, v23 | ⟨v23, r23 | ⟨r23, e23⟩⟩⟩
  · exact Or.inl (lt_trans t12 t23)
  · exact Or.inl (t23 ▸ t12)
  · exact Or.inl (t23 ▸ t12)
  · exact Or.inl (t23 ▸ t12)
  · exact Or.inl (t12.symm ▸ t23)
  · exact Or.inr ⟨t12.trans t23, Or.inl (lt_trans v12 v23)⟩
  · exact Or.inr ⟨t12.trans t23, Or.inl (v23 ▸ v12)⟩
  · exact Or.inr ⟨t12.trans t23, Or.inl (v23 ▸ v12)⟩
  · exact Or.inl (t12.symm ▸ t23)
  · exact Or.inr ⟨t12.trans t23, Or.inl (v12.symm ▸ v23)⟩
  · exact Or.inr ⟨t12.trans t23, Or.inr ⟨v12.trans v23, Or.inl (lt_trans r12 r23)⟩⟩
  · exact Or.inr ⟨t12.trans t23, Or.inr ⟨v12.trans v23, Or.inl (r23 ▸ r12)⟩⟩
  · exact Or.inl (t12.symm ▸ t23)
  · exact Or.inr ⟨t12.trans t23, Or.inl (v12.symm ▸ v23)⟩
  · exact Or.inr ⟨t12.trans t23, Or.inr ⟨v12.trans v23, Or.inl (r12.symm ▸ r23)⟩⟩
  · exact Or.inr ⟨t12.trans t23, Or.inr ⟨v12.trans v23, Or.inr ⟨r12.trans r23, lt_trans e12 e23⟩⟩⟩

private lemma gammaCopyLt_trich (I : GammaRoommatesInstance V E) (orient : E → V) {eIdx : E → ℕ}
    (heIdx : Function.Injective eIdx) (v : V) (c₁ c₂ : E × Fin 4) :
    gammaCopyLt I orient eIdx v c₁ c₂ ∨ c₁ = c₂ ∨ gammaCopyLt I orient eIdx v c₂ c₁ := by
  unfold gammaCopyLt
  rcases lt_trichotomy (gammaTier orient v c₁) (gammaTier orient v c₂) with h | ht | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy (gammaVal I orient v c₁) (gammaVal I orient v c₂) with h | hv | h
    · exact Or.inl (Or.inr ⟨ht, Or.inl h⟩)
    · rcases lt_trichotomy (gammaRole orient v c₁.1 c₁.2).val
          (gammaRole orient v c₂.1 c₂.2).val with h | hr | h
      · exact Or.inl (Or.inr ⟨ht, Or.inr ⟨hv, Or.inl h⟩⟩)
      · rcases lt_trichotomy (eIdx c₁.1) (eIdx c₂.1) with h | he | h
        · exact Or.inl (Or.inr ⟨ht, Or.inr ⟨hv, Or.inr ⟨hr, h⟩⟩⟩)
        · right; left
          have h1 : c₁.1 = c₂.1 := heIdx he
          have h2 : c₁.2 = c₂.2 := gammaRole_inj orient v c₁.1 (Fin.ext (h1 ▸ hr))
          exact Prod.ext h1 h2
        · exact Or.inr (Or.inr (Or.inr ⟨ht.symm, Or.inr ⟨hv.symm, Or.inr ⟨hr.symm, h⟩⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨ht.symm, Or.inr ⟨hv.symm, Or.inl h⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨ht.symm, Or.inl h⟩))
  · exact Or.inr (Or.inr (Or.inl h))

/-- Fine-tuned Step 1 for `Max-γ-fSRTI` (`main.tex:343-350`): the 4-copy strict roommates instance
`I'` on `copyMultigraph I.graph Prod.fst`. -/
noncomputable def gammaCopyInstance [Fintype E] (I : GammaRoommatesInstance V E)
    (orient : E → V) {eIdx : E → ℕ} (heIdx : Function.Injective eIdx) :
    StrictRoommatesInstance V (E × Fin 4) where
  graph := copyMultigraph I.graph Prod.fst
  loopless := copyMultigraph_isLoopless I.loopless Prod.fst
  pref v c := ordRank (gammaCopyLt I orient eIdx v) c
  pref_nonneg _ c _ := le_of_lt (ordRank_pos _ c)
  prefEmpty _ := 0
  prefEmpty_nonpos _ := le_refl 0
  pref_strict v _ _ _ _ hne :=
    ordRank_ne_of_ne (gammaCopyLt_irrefl I orient eIdx v) (gammaCopyLt_trans I orient eIdx v)
      (gammaCopyLt_trich I orient heIdx v) hne
  prefEmpty_lt_pref _ c _ := ordRank_pos _ c

/-- Characterization of edge incidence in `gammaCopyInstance`. -/
theorem gammaCopyInstance_isLink [Fintype E] (I : GammaRoommatesInstance V E)
    (orient : E → V) {eIdx : E → ℕ} (heIdx : Function.Injective eIdx)
    {c : E × Fin 4} {u w : V} :
    (gammaCopyInstance I orient heIdx).graph.IsLink c u w ↔ I.graph.IsLink c.1 u w :=
  copyMultigraph_isLink I.graph Prod.fst c u w

/-- Characterization of the strict preference order in `gammaCopyInstance`. -/
theorem gammaCopyInstance_pref_lt_iff [Fintype E] (I : GammaRoommatesInstance V E)
    (orient : E → V) {eIdx : E → ℕ} (heIdx : Function.Injective eIdx)
    (v : V) (c₁ c₂ : E × Fin 4) :
    (gammaCopyInstance I orient heIdx).pref v c₁ < (gammaCopyInstance I orient heIdx).pref v c₂ ↔
      gammaCopyLt I orient eIdx v c₁ c₂ :=
  ordRank_lt_iff (gammaCopyLt_irrefl I orient eIdx v) (gammaCopyLt_trans I orient eIdx v)
    (gammaCopyLt_trich I orient heIdx v) c₁ c₂

private lemma gammaCopy_b_beats_all [Fintype E] (I : GammaRoommatesInstance V E)
    (orient : E → V) {eIdx : E → ℕ} (heIdx : Function.Injective eIdx)
    {v : V} {e f : E} {k₁ k₂ : Fin 4}
    (hf : I.graph.Inc f v)
    (hr1 : gammaRole orient v e k₁ = 1)
    (hge : I.pref v e ≥ I.pref v f + I.gamma v e) :
    (gammaCopyInstance I orient heIdx).pref v (f, k₂) <
      (gammaCopyInstance I orient heIdx).pref v (e, k₁) := by
  rw [gammaCopyInstance_pref_lt_iff]
  unfold gammaCopyLt gammaTier gammaVal
  have ht1 : (if gammaRole orient v e k₁ = 3 then 0 else 1) = 1 := by simp [hr1]
  have hgv1 : (match gammaRole orient v e k₁ with
      | 0 => I.pref v e | 1 => I.pref v e - I.gamma v e
      | 2 => I.pref v e - I.delta v e | 3 => I.pref v e) = I.pref v e - I.gamma v e := by
    rw [hr1]
  have hgp : 0 < I.gamma v f := I.gamma_pos v f hf
  have hgd : I.gamma v f < I.delta v f := I.gamma_lt_delta v f hf
  match h2 : gammaRole orient v f k₂ with
  | 0 =>
    right; refine ⟨by simp [hr1], ?_⟩
    by_cases heq : I.pref v f = I.pref v e - I.gamma v e
    · right; refine ⟨by rw [hgv1]; exact heq, Or.inl ?_⟩
      simp [hr1]
    · left; rw [hgv1]; exact lt_of_le_of_ne (by linarith) heq
  | 1 =>
    right; refine ⟨by simp [hr1], Or.inl ?_⟩
    rw [hgv1]; linarith
  | 2 =>
    right; refine ⟨by simp [hr1], Or.inl ?_⟩
    rw [hgv1]; linarith
  | 3 =>
    left; simp [hr1]

private lemma gammaCopy_c_beats_all [Fintype E] (I : GammaRoommatesInstance V E)
    (orient : E → V) {eIdx : E → ℕ} (heIdx : Function.Injective eIdx)
    {v : V} {e f : E} {k₁ k₂ : Fin 4}
    (hf : I.graph.Inc f v)
    (hr1 : gammaRole orient v e k₁ = 2)
    (hge : I.pref v e ≥ I.pref v f + I.delta v e) :
    (gammaCopyInstance I orient heIdx).pref v (f, k₂) <
      (gammaCopyInstance I orient heIdx).pref v (e, k₁) := by
  rw [gammaCopyInstance_pref_lt_iff]
  unfold gammaCopyLt gammaTier gammaVal
  have hgv1 : (match gammaRole orient v e k₁ with
      | 0 => I.pref v e | 1 => I.pref v e - I.gamma v e
      | 2 => I.pref v e - I.delta v e | 3 => I.pref v e) = I.pref v e - I.delta v e := by
    rw [hr1]
  have hgp : 0 < I.gamma v f := I.gamma_pos v f hf
  have hgd : I.gamma v f < I.delta v f := I.gamma_lt_delta v f hf
  match h2 : gammaRole orient v f k₂ with
  | 0 =>
    right; refine ⟨by simp [hr1], ?_⟩
    by_cases heq : I.pref v f = I.pref v e - I.delta v e
    · right; refine ⟨by rw [hgv1]; exact heq, Or.inl ?_⟩
      simp [hr1]
    · left; rw [hgv1]; exact lt_of_le_of_ne (by linarith) heq
  | 1 =>
    right; refine ⟨by simp [hr1], Or.inl ?_⟩
    rw [hgv1]; linarith
  | 2 =>
    right; refine ⟨by simp [hr1], Or.inl ?_⟩
    rw [hgv1]; linarith
  | 3 =>
    left; simp [hr1]

private lemma gammaCopy_a_le_implies [Fintype E] (I : GammaRoommatesInstance V E)
    (orient : E → V) {eIdx : E → ℕ} (heIdx : Function.Injective eIdx)
    {v : V} {e f : E} {k₁ k₂ : Fin 4}
    (hr1 : gammaRole orient v e k₁ = 0)
    (hle : (gammaCopyInstance I orient heIdx).pref v (e, k₁) ≤
      (gammaCopyInstance I orient heIdx).pref v (f, k₂)) :
    gammaRole orient v f k₂ ≠ 3 ∧
    (gammaRole orient v f k₂ = 1 → I.pref v f ≥ I.pref v e + I.gamma v f) ∧
    (gammaRole orient v f k₂ = 2 → I.pref v f ≥ I.pref v e + I.delta v f) := by
  have hnotgt : ¬ gammaCopyLt I orient eIdx v (f, k₂) (e, k₁) := by
    intro hlt
    exact not_lt_of_ge hle ((gammaCopyInstance_pref_lt_iff I orient heIdx v _ _).mpr hlt)
  refine ⟨?_, ?_, ?_⟩
  · intro hr2
    apply hnotgt
    unfold gammaCopyLt gammaTier
    left; simp [hr1, hr2]
  · intro hr2
    by_contra hlt
    push Not at hlt
    apply hnotgt
    unfold gammaCopyLt gammaTier gammaVal
    right; refine ⟨by simp [hr1, hr2], Or.inl ?_⟩
    rw [hr1, hr2]; linarith
  · intro hr2
    by_contra hlt
    push Not at hlt
    apply hnotgt
    unfold gammaCopyLt gammaTier gammaVal
    right; refine ⟨by simp [hr1, hr2], Or.inl ?_⟩
    rw [hr1, hr2]; linarith

/-- **Theorem 1 Claim 1 (`main.tex:377-383`)**: the projection `M` of any stable half-matching `M'`
in `gammaCopyInstance` is a `γ`-stable half-matching of `I`. -/
theorem gammaCopy_projection_isGammaStable [Fintype E] (I : GammaRoommatesInstance V E)
    {orient : E → V} (horient : ∀ e, I.graph.Inc e (orient e))
    {eIdx : E → ℕ} (heIdx : Function.Injective eIdx)
    {M' : E × Fin 4 → ℝ}
    (hM'_half : IsHalfMatching (gammaCopyInstance I orient heIdx).graph M')
    (hM'_stab : (gammaCopyInstance I orient heIdx).toRoommatesInstance.IsWeaklyStable M') :
    IsHalfMatching I.graph (metaProjection Prod.fst M') ∧
    I.IsGammaStable (metaProjection Prod.fst M') := by
  let M := metaProjection Prod.fst M'
  have hM_half : IsHalfMatching I.graph M := isHalfMatching_metaProjection I.graph Prod.fst hM'_half
  refine ⟨hM_half, hM_half.toFractional, fun e hblock => ?_⟩
  obtain ⟨u, w, hlink, hu, hw⟩ := (I.isGammaBlocking_iff M e).mp hblock
  have hMe_lt : M e < 1 := I.lt_one_of_isGammaBlocking hM_half.toFractional hblock
  obtain ⟨k, hku, hkw_val⟩ := exists_gammaCopy_with_role I.loopless horient hlink 1
  have hkw : gammaRole orient w e k = 2 := Fin.ext (by simp [hkw_val])
  have hlink' : (gammaCopyInstance I orient heIdx).graph.IsLink (e, k) u w :=
    (copyMultigraph_isLink I.graph Prod.fst (e, k) u w).mpr hlink
  have hM'lt : M' (e, k) < 1 :=
    lt_of_le_of_lt (le_metaProjection Prod.fst hM'_half.toFractional.nonneg (e, k)) hMe_lt
  rcases StrictRoommatesInstance.IsWeaklyStable.dominated_at_endpoint hM'_stab hlink' hM'lt with
    ⟨hsat_u, hdom_u⟩ | ⟨hsat_w, hdom_w⟩
  · have hsat_Mu : IsSaturated I.graph M u :=
      (isSaturated_metaProjection_iff I.graph Prod.fst M' u).mpr hsat_u
    obtain ⟨f, hf_inc, hf_pos, hf_val⟩ :=
      I.toRoommatesInstance.exists_pos_edge_worstPref hM_half.toFractional hsat_Mu
    obtain ⟨⟨f', kf⟩, hf_eq, hM'f_pos⟩ :=
      (pos_metaProjection_iff Prod.fst hM'_half.toFractional.nonneg f).mp hf_pos
    dsimp only at hf_eq; subst hf_eq
    have hle := hdom_u (f', kf) ((copyMultigraph_inc I.graph Prod.fst _ u).mpr hf_inc) hM'f_pos
    have hlt := gammaCopy_b_beats_all (k₂ := kf) I orient heIdx hf_inc hku (by linarith)
    exact not_lt_of_ge hle hlt
  · have hsat_Mw : IsSaturated I.graph M w :=
      (isSaturated_metaProjection_iff I.graph Prod.fst M' w).mpr hsat_w
    obtain ⟨f, hf_inc, hf_pos, hf_val⟩ :=
      I.toRoommatesInstance.exists_pos_edge_worstPref hM_half.toFractional hsat_Mw
    obtain ⟨⟨f', kf⟩, hf_eq, hM'f_pos⟩ :=
      (pos_metaProjection_iff Prod.fst hM'_half.toFractional.nonneg f).mp hf_pos
    dsimp only at hf_eq; subst hf_eq
    have hle := hdom_w (f', kf) ((copyMultigraph_inc I.graph Prod.fst _ w).mpr hf_inc) hM'f_pos
    have hlt := gammaCopy_c_beats_all (k₂ := kf) I orient heIdx hf_inc hkw (by linarith)
    exact not_lt_of_ge hle hlt

/-- **Theorem 1 Claim 2 (`claim:maxsrti`, `main.tex:385-402`)**: for any `γ`-stable half-matching
`N`, `matchingSize N ≤ (3 / 2) * matchingSize M`. -/
theorem claim_maxsrti_approx_halfMatching [Fintype E] (I : GammaRoommatesInstance V E)
    {orient : E → V} (horient : ∀ e, I.graph.Inc e (orient e))
    {eIdx : E → ℕ} (heIdx : Function.Injective eIdx)
    {M' : E × Fin 4 → ℝ}
    (hM'_half : IsHalfMatching (gammaCopyInstance I orient heIdx).graph M')
    (hM'_stab : (gammaCopyInstance I orient heIdx).toRoommatesInstance.IsWeaklyStable M')
    {N : E → ℝ} (hN_half : IsHalfMatching I.graph N) (hN_stab : I.IsGammaStable N) :
    matchingSize N ≤ (3 / 2 : ℝ) * matchingSize (metaProjection Prod.fst M') := by
  let M := metaProjection Prod.fst M'
  have hM_half : IsHalfMatching I.graph M := isHalfMatching_metaProjection I.graph Prod.fst hM'_half
  obtain ⟨M'', hM''_bip, hM''_card, hM''_edge, hM''_sat⟩ :=
    exists_doubleCoverMatching I.loopless hM_half
  obtain ⟨N'', hN''_bip, hN''_card, hN''_edge, _⟩ :=
    exists_doubleCoverMatching I.loopless hN_half
  by_contra hgt
  push Not at hgt
  have hcard_gt : 3 * M''.card < 2 * N''.card := by
    have hr : (3 * M''.card : ℝ) < (2 * N''.card : ℝ) := by
      have h1 : (M''.card : ℝ) = 2 * matchingSize M := hM''_card
      have h2 : (N''.card : ℝ) = 2 * matchingSize N := hN''_card
      linarith
    exact_mod_cast hr
  rcases bipartite_three_halves_or_short_component hM''_bip hN''_bip hcard_gt with
    ⟨u, w, huwN, hu_unm, hw_unm⟩ |
    ⟨v₁, v₂, v₃, v₄, heN, hfM, hgN, hv1_unm, hv4_unm, _, _⟩
  · obtain ⟨e, hlink, _⟩ := hN''_edge (u, w) huwN
    have hu_unsat : ¬ IsSaturated (gammaCopyInstance I orient heIdx).graph M' u := fun hs =>
      hu_unm ((hM''_sat u).mp ((isSaturated_metaProjection_iff I.graph Prod.fst M' u).mpr hs)).1
    have hw_unsat : ¬ IsSaturated (gammaCopyInstance I orient heIdx).graph M' w := fun hs =>
      hw_unm ((hM''_sat w).mp ((isSaturated_metaProjection_iff I.graph Prod.fst M' w).mpr hs)).2
    have hlink' : (gammaCopyInstance I orient heIdx).graph.IsLink (e, 0) u w :=
      (copyMultigraph_isLink I.graph Prod.fst (e, 0) u w).mpr hlink
    have hM'lt : M' (e, 0) < 1 := by
      have hu_u : IsUnsaturated (gammaCopyInstance I orient heIdx).graph M' u :=
        (hM'_half.toFractional.isUnsaturated_iff_not_isSaturated u).mpr hu_unsat
      have hle : M' (e, 0) ≤ vertexLoad (gammaCopyInstance I orient heIdx).graph M' u := by
        rw [vertexLoad_eq]
        exact Finset.single_le_sum (fun c _ => hM'_half.toFractional.nonneg c)
          ((mem_incEdges _).mpr (inc_left_of_isLink hlink'))
      linarith [(isUnsaturated_iff _ _ _).mp hu_u]
    rcases StrictRoommatesInstance.IsWeaklyStable.dominated_at_endpoint hM'_stab hlink' hM'lt with
      ⟨hs, _⟩ | ⟨hs, _⟩
    · exact hu_unsat hs
    · exact hw_unsat hs
  · obtain ⟨e, hle, hNe_pos⟩ := hN''_edge (v₁, v₂) heN
    obtain ⟨f, hlf, hMf_pos⟩ := hM''_edge (v₃, v₂) hfM
    obtain ⟨g, hlg, hNg_pos⟩ := hN''_edge (v₃, v₄) hgN
    dsimp only at hle hlf hlg
    have hv1_unsat : ¬ IsSaturated (gammaCopyInstance I orient heIdx).graph M' v₁ := fun hs =>
      hv1_unm ((hM''_sat v₁).mp ((isSaturated_metaProjection_iff I.graph Prod.fst M' v₁).mpr hs)).1
    have hv4_unsat : ¬ IsSaturated (gammaCopyInstance I orient heIdx).graph M' v₄ := fun hs =>
      hv4_unm ((hM''_sat v₄).mp ((isSaturated_metaProjection_iff I.graph Prod.fst M' v₄).mpr hs)).2
    obtain ⟨⟨f', kf⟩, hf_eq, hM'f_pos⟩ :=
      (pos_metaProjection_iff Prod.fst hM'_half.toFractional.nonneg f).mp hMf_pos
    dsimp only at hf_eq; subst hf_eq
    obtain ⟨ke, hke_v2, _⟩ := exists_gammaCopy_with_role I.loopless horient hle.symm 0
    have hle' : (gammaCopyInstance I orient heIdx).graph.IsLink (e, ke) v₂ v₁ :=
      (copyMultigraph_isLink I.graph Prod.fst (e, ke) v₂ v₁).mpr hle.symm
    have hM'e_lt : M' (e, ke) < 1 := by
      have hv1_u : IsUnsaturated (gammaCopyInstance I orient heIdx).graph M' v₁ :=
        (hM'_half.toFractional.isUnsaturated_iff_not_isSaturated v₁).mpr hv1_unsat
      have hle_load : M' (e, ke) ≤ vertexLoad (gammaCopyInstance I orient heIdx).graph M' v₁ := by
        rw [vertexLoad_eq]
        exact Finset.single_le_sum (fun c _ => hM'_half.toFractional.nonneg c)
          ((mem_incEdges _).mpr (inc_right_of_isLink hle'))
      linarith [(isUnsaturated_iff _ _ _).mp hv1_u]
    have hdom_v2 : (gammaCopyInstance I orient heIdx).pref v₂ (e, ke) ≤
        (gammaCopyInstance I orient heIdx).pref v₂ (f', kf) := by
      rcases StrictRoommatesInstance.IsWeaklyStable.dominated_at_endpoint hM'_stab hle' hM'e_lt with
        ⟨_, hdom⟩ | ⟨hs, _⟩
      · exact hdom (f', kf)
          ((copyMultigraph_inc I.graph Prod.fst _ v₂).mpr (inc_right_of_isLink hlf)) hM'f_pos
      · exact absurd hs hv1_unsat
    obtain ⟨kg, hkg_v3, _⟩ := exists_gammaCopy_with_role I.loopless horient hlg 0
    have hlg' : (gammaCopyInstance I orient heIdx).graph.IsLink (g, kg) v₃ v₄ :=
      (copyMultigraph_isLink I.graph Prod.fst (g, kg) v₃ v₄).mpr hlg
    have hM'g_lt : M' (g, kg) < 1 := by
      have hv4_u : IsUnsaturated (gammaCopyInstance I orient heIdx).graph M' v₄ :=
        (hM'_half.toFractional.isUnsaturated_iff_not_isSaturated v₄).mpr hv4_unsat
      have hle_load : M' (g, kg) ≤ vertexLoad (gammaCopyInstance I orient heIdx).graph M' v₄ := by
        rw [vertexLoad_eq]
        exact Finset.single_le_sum (fun c _ => hM'_half.toFractional.nonneg c)
          ((mem_incEdges _).mpr (inc_right_of_isLink hlg'))
      linarith [(isUnsaturated_iff _ _ _).mp hv4_u]
    have hdom_v3 : (gammaCopyInstance I orient heIdx).pref v₃ (g, kg) ≤
        (gammaCopyInstance I orient heIdx).pref v₃ (f', kf) := by
      rcases StrictRoommatesInstance.IsWeaklyStable.dominated_at_endpoint hM'_stab hlg' hM'g_lt with
        ⟨_, hdom⟩ | ⟨hs, _⟩
      · exact hdom (f', kf)
          ((copyMultigraph_inc I.graph Prod.fst _ v₃).mpr (inc_left_of_isLink hlf)) hM'f_pos
      · exact absurd hs hv4_unsat
    obtain ⟨hv2_ne3, hv2_b, hv2_c⟩ := gammaCopy_a_le_implies I orient heIdx hke_v2 hdom_v2
    obtain ⟨hv3_ne3, hv3_b, hv3_c⟩ := gammaCopy_a_le_implies I orient heIdx hkg_v3 hdom_v3
    have hsum3 := gammaRole_sum_eq_three I.loopless horient hlf kf
    have hwp_v2 : I.toRoommatesInstance.worstPref N v₂ ≤ I.pref v₂ e :=
      I.toRoommatesInstance.worstPref_le_of_pos hN_half.toFractional
        (inc_right_of_isLink hle) hNe_pos
    have hwp_v3 : I.toRoommatesInstance.worstPref N v₃ ≤ I.pref v₃ g :=
      I.toRoommatesInstance.worstPref_le_of_pos hN_half.toFractional
        (inc_left_of_isLink hlg) hNg_pos
    have hcases : (gammaRole orient v₂ f' kf = 1 ∧ gammaRole orient v₃ f' kf = 2) ∨
        (gammaRole orient v₂ f' kf = 2 ∧ gammaRole orient v₃ f' kf = 1) := by
      have hv2_val : (gammaRole orient v₂ f' kf).val ≠ 3 := fun h => hv2_ne3 (Fin.ext h)
      have hv3_val : (gammaRole orient v₃ f' kf).val ≠ 3 := fun h => hv3_ne3 (Fin.ext h)
      have hlt2 := (gammaRole orient v₂ f' kf).isLt
      have hlt3 := (gammaRole orient v₃ f' kf).isLt
      by_cases h1 : (gammaRole orient v₂ f' kf).val = 1
      · left; exact ⟨Fin.ext h1, Fin.ext (by omega)⟩
      · right; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    rcases hcases with ⟨h21, h32⟩ | ⟨h22, h31⟩
    · have hp2 := hv2_b h21
      have hp3 := hv3_c h32
      exact hN_stab.no_gammaBlocking f'
        ((I.isGammaBlocking_iff N f').mpr ⟨v₂, v₃, hlf.symm, by linarith, by linarith⟩)
    · have hp2 := hv2_c h22
      have hp3 := hv3_b h31
      exact hN_stab.no_gammaBlocking f'
        ((I.isGammaBlocking_iff N f').mpr ⟨v₃, v₂, hlf, by linarith, by linarith⟩)

/-- **Theorem 1 (parameterized, `thm:maxsrti`, `main.tex:370-372`)**: the projection `M` of ANY
stable half-matching `M'` of `gammaCopyInstance` is a `γ`-stable half-matching whose size is at
least `(2 / 3)` of EVERY `γ`-stable fractional-matching `N`. -/
theorem thm_maxsrti_of_stable [Finite V] [Fintype E] (I : GammaRoommatesInstance V E)
    {orient : E → V} (horient : ∀ e, I.graph.Inc e (orient e))
    {eIdx : E → ℕ} (heIdx : Function.Injective eIdx)
    {M' : E × Fin 4 → ℝ}
    (hM'_half : IsHalfMatching (gammaCopyInstance I orient heIdx).graph M')
    (hM'_stab : (gammaCopyInstance I orient heIdx).toRoommatesInstance.IsWeaklyStable M') :
    IsHalfMatching I.graph (metaProjection Prod.fst M') ∧
    I.IsGammaStable (metaProjection Prod.fst M') ∧
    ∀ N : E → ℝ, I.IsGammaStable N →
      matchingSize N ≤ (3 / 2 : ℝ) * matchingSize (metaProjection Prod.fst M') := by
  obtain ⟨hM_half, hM_stab⟩ := gammaCopy_projection_isGammaStable I horient heIdx hM'_half hM'_stab
  refine ⟨hM_half, hM_stab, fun N hN => ?_⟩
  obtain ⟨H, hH_half, hH_stab, hNH⟩ := exists_halfMatching_gammaStable_ge I hN
  exact le_trans hNH
    (claim_maxsrti_approx_halfMatching I horient heIdx hM'_half hM'_stab hH_half hH_stab)

/-- **Theorem 1 (`thm:maxsrti`, `main.tex:370-372`)**: every finite `Max-γ-fSRTI` instance admits
a `γ`-stable half-matching `M` (constructed by Csáji's 4-copy meta-algorithm via Tan's algorithm)
that achieves a `3/2`-approximation to the maximum size of any `γ`-stable fractional-matching. -/
theorem thm_maxsrti [Finite V] [Fintype E] (I : GammaRoommatesInstance V E) :
    ∃ M : E → ℝ, IsHalfMatching I.graph M ∧ I.IsGammaStable M ∧
      ∀ N : E → ℝ, I.IsGammaStable N → matchingSize N ≤ (3 / 2 : ℝ) * matchingSize M := by
  classical
  let orient : E → V := fun e => (I.graph.exists_isLink e).choose
  have horient : ∀ e, I.graph.Inc e (orient e) := fun e =>
    inc_left_of_isLink (I.graph.exists_isLink e).choose_spec.choose_spec
  let eIdx : E → ℕ := fun e => (Fintype.equivFin E e).val
  have heIdx : Function.Injective eIdx := fun e₁ e₂ h =>
    (Fintype.equivFin E).injective (Fin.ext h)
  let I' := gammaCopyInstance I orient heIdx
  exact ⟨metaProjection Prod.fst (tanHalfMatching I'),
    thm_maxsrti_of_stable I horient heIdx
      (tanHalfMatching_isHalfMatching I') (tanHalfMatching_isWeaklyStable I')⟩

/-- **Unconditional Lemma 1 (`main.tex:353-355`)**: every finite `Max-γ-fSRTI` instance admits a
half-integral optimal solution (combining `lemma1_exists_optimal_halfMatching_gammaStable` with
unconditional existence from `thm_maxsrti`). -/
theorem lemma1_exists_optimal_halfMatching_gammaStable_unconditional [Finite V] [Fintype E]
    (I : GammaRoommatesInstance V E) :
    ∃ H : E → ℝ, IsHalfMatching I.graph H ∧ I.IsGammaStable H ∧
      ∀ N, I.IsGammaStable N → matchingSize N ≤ matchingSize H := by
  obtain ⟨M, _, hM_stab, _⟩ := thm_maxsrti I
  exact lemma1_exists_optimal_halfMatching_gammaStable I ⟨M, hM_stab⟩

end MaxGammaSRTI

/-! ### Section 3.1.1: Maximum Size Weakly Stable Fractional-Matching (`Max-fSRTI`) -/

section MaxSRTISimple

variable {V : Type u} {E : Type v}

/-- Role `0` (best `e^i`), `1` (middle `e^0`), `2` (worst `e^j`) of parallel copy `(e, k)` from
the viewpoint of vertex `v` (`main.tex:410`). -/
noncomputable def weakRole (orient : E → V) (v : V) (e : E) (k : Fin 3) : Fin 3 := by
  classical
  exact if v = orient e then k else ⟨2 - k.val, by omega⟩

theorem weakRole_of_eq (orient : E → V) {v : V} {e : E} (hv : v = orient e) (k : Fin 3) :
    weakRole orient v e k = k := by
  classical simp [weakRole, hv]

theorem weakRole_of_ne (orient : E → V) {v : V} {e : E} (hv : v ≠ orient e) (k : Fin 3) :
    (weakRole orient v e k).val = 2 - k.val := by
  classical simp [weakRole, hv]

theorem weakRole_sum_eq_two {G : Multigraph V E} (hG : G.IsLoopless)
    {orient : E → V} (horient : ∀ e, G.Inc e (orient e))
    {e : E} {u w : V} (hlink : G.IsLink e u w) (k : Fin 3) :
    (weakRole orient u e k).val + (weakRole orient w e k).val = 2 := by
  classical
  have huw : u ≠ w := hG.ne_of_isLink hlink
  have hmem : orient e ∈ G.ends e := (Multigraph.inc_iff G).mp (horient e)
  rw [hlink.ends_eq, Sym2.mem_iff] at hmem
  rcases hmem with h1 | h2
  · have hwn : w ≠ orient e := fun h => huw (h1.symm.trans h.symm)
    simp only [weakRole, h1.symm, ↓reduceIte, hwn]; omega
  · have hun : u ≠ orient e := fun h => huw (h.trans h2)
    simp only [weakRole, h2.symm, ↓reduceIte, hun]; omega

theorem weakRole_one (orient : E → V) (v : V) (e : E) :
    weakRole orient v e 1 = 1 := by
  classical
  dsimp only [weakRole]; split_ifs <;> ext <;> rfl

theorem exists_weakCopy_best {G : Multigraph V E} (hG : G.IsLoopless)
    {orient : E → V} (horient : ∀ e, G.Inc e (orient e))
    {e : E} {u w : V} (hlink : G.IsLink e u w) :
    ∃ k : Fin 3, weakRole orient u e k = 0 ∧ weakRole orient w e k = 2 := by
  classical
  let k : Fin 3 := if u = orient e then 0 else 2
  have hu : weakRole orient u e k = 0 := by
    dsimp only [weakRole, k]; split_ifs <;> ext <;> rfl
  have hsum := weakRole_sum_eq_two hG horient hlink k
  rw [hu] at hsum
  exact ⟨k, hu, Fin.ext (by omega)⟩

private theorem weakRole_inj (orient : E → V) (v : V) (e : E) :
    Function.Injective (weakRole orient v e) := by
  classical
  intro k₁ k₂ h
  dsimp only [weakRole] at h
  by_cases hv : v = orient e
  · simpa only [hv, ↓reduceIte] using h
  · simp only [hv, ↓reduceIte, Fin.mk.injEq] at h
    exact Fin.ext (by omega)

/-- Tier (`0` for worst `role = 2`, `1` for best/middle `role ∈ {0, 1}`). -/
noncomputable def weakTier (orient : E → V) (v : V) (c : E × Fin 3) : ℕ :=
  if weakRole orient v c.1 c.2 = 2 then 0 else 1

theorem weakTier_eq_ite (orient : E → V) (v : V) (c : E × Fin 3) :
    weakTier orient v c = if (weakRole orient v c.1 c.2).val = 2 then 0 else 1 := by
  unfold weakTier
  have hiff : weakRole orient v c.1 c.2 = 2 ↔ (weakRole orient v c.1 c.2).val = 2 :=
    ⟨fun h => by rw [h]; rfl, fun h => Fin.ext h⟩
  simp only [hiff]

/-- Role tie-breaker within tier 1: best (`role = 0`) gets `2`, middle (`role = 1`) gets `1`,
worst (`role = 2`) gets `0`, implementing `e^i ≻ e^0` on value ties (`main.tex:410`). -/
noncomputable def weakRoleScore (orient : E → V) (v : V) (c : E × Fin 3) : ℕ :=
  2 - (weakRole orient v c.1 c.2).val

theorem weakRoleScore_eq_sub (orient : E → V) (v : V) (c : E × Fin 3) :
    weakRoleScore orient v c = 2 - (weakRole orient v c.1 c.2).val := by rfl

/-- Strict lexicographic preference order on `E × Fin 3` at vertex `v` (`main.tex:410-412`). -/
@[expose] def weakCopyLt (I : RoommatesInstance V E) (orient : E → V) (eIdx : E → ℕ)
    (v : V) (c₁ c₂ : E × Fin 3) : Prop :=
  weakTier orient v c₁ < weakTier orient v c₂ ∨
  (weakTier orient v c₁ = weakTier orient v c₂ ∧
    (I.pref v c₁.1 < I.pref v c₂.1 ∨
    (I.pref v c₁.1 = I.pref v c₂.1 ∧
      (weakRoleScore orient v c₁ < weakRoleScore orient v c₂ ∨
      (weakRoleScore orient v c₁ = weakRoleScore orient v c₂ ∧
        eIdx c₁.1 < eIdx c₂.1)))))

/-- Lexicographic characterization of `weakCopyLt`. -/
theorem weakCopyLt_iff (I : RoommatesInstance V E) (orient : E → V) (eIdx : E → ℕ)
    (v : V) (c₁ c₂ : E × Fin 3) :
    weakCopyLt I orient eIdx v c₁ c₂ ↔
      weakTier orient v c₁ < weakTier orient v c₂ ∨
      (weakTier orient v c₁ = weakTier orient v c₂ ∧
        (I.pref v c₁.1 < I.pref v c₂.1 ∨
        (I.pref v c₁.1 = I.pref v c₂.1 ∧
          (weakRoleScore orient v c₁ < weakRoleScore orient v c₂ ∨
          (weakRoleScore orient v c₁ = weakRoleScore orient v c₂ ∧
            eIdx c₁.1 < eIdx c₂.1))))) := by rfl

private lemma weakCopyLt_irrefl (I : RoommatesInstance V E) (orient : E → V) (eIdx : E → ℕ)
    (v : V) (c : E × Fin 3) : ¬ weakCopyLt I orient eIdx v c c := by
  unfold weakCopyLt
  rintro (h | ⟨_, h | ⟨_, h | ⟨_, h⟩⟩⟩) <;> exact lt_irrefl _ h

private lemma weakCopyLt_trans (I : RoommatesInstance V E) (orient : E → V) (eIdx : E → ℕ)
    (v : V) (c₁ c₂ c₃ : E × Fin 3)
    (h12 : weakCopyLt I orient eIdx v c₁ c₂) (h23 : weakCopyLt I orient eIdx v c₂ c₃) :
    weakCopyLt I orient eIdx v c₁ c₃ := by
  unfold weakCopyLt at h12 h23 ⊢
  rcases h12 with t12 | ⟨t12, v12 | ⟨v12, r12 | ⟨r12, e12⟩⟩⟩ <;>
    rcases h23 with t23 | ⟨t23, v23 | ⟨v23, r23 | ⟨r23, e23⟩⟩⟩
  · exact Or.inl (lt_trans t12 t23)
  · exact Or.inl (t23 ▸ t12)
  · exact Or.inl (t23 ▸ t12)
  · exact Or.inl (t23 ▸ t12)
  · exact Or.inl (t12.symm ▸ t23)
  · exact Or.inr ⟨t12.trans t23, Or.inl (lt_trans v12 v23)⟩
  · exact Or.inr ⟨t12.trans t23, Or.inl (v23 ▸ v12)⟩
  · exact Or.inr ⟨t12.trans t23, Or.inl (v23 ▸ v12)⟩
  · exact Or.inl (t12.symm ▸ t23)
  · exact Or.inr ⟨t12.trans t23, Or.inl (v12.symm ▸ v23)⟩
  · exact Or.inr ⟨t12.trans t23, Or.inr ⟨v12.trans v23, Or.inl (lt_trans r12 r23)⟩⟩
  · exact Or.inr ⟨t12.trans t23, Or.inr ⟨v12.trans v23, Or.inl (r23 ▸ r12)⟩⟩
  · exact Or.inl (t12.symm ▸ t23)
  · exact Or.inr ⟨t12.trans t23, Or.inl (v12.symm ▸ v23)⟩
  · exact Or.inr ⟨t12.trans t23, Or.inr ⟨v12.trans v23, Or.inl (r12.symm ▸ r23)⟩⟩
  · exact Or.inr ⟨t12.trans t23, Or.inr ⟨v12.trans v23, Or.inr ⟨r12.trans r23, lt_trans e12 e23⟩⟩⟩

private lemma weakCopyLt_trich (I : RoommatesInstance V E) (orient : E → V) {eIdx : E → ℕ}
    (heIdx : Function.Injective eIdx) (v : V) (c₁ c₂ : E × Fin 3) :
    weakCopyLt I orient eIdx v c₁ c₂ ∨ c₁ = c₂ ∨ weakCopyLt I orient eIdx v c₂ c₁ := by
  unfold weakCopyLt
  rcases lt_trichotomy (weakTier orient v c₁) (weakTier orient v c₂) with h | ht | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy (I.pref v c₁.1) (I.pref v c₂.1) with h | hv | h
    · exact Or.inl (Or.inr ⟨ht, Or.inl h⟩)
    · rcases lt_trichotomy (weakRoleScore orient v c₁) (weakRoleScore orient v c₂) with h | hr | h
      · exact Or.inl (Or.inr ⟨ht, Or.inr ⟨hv, Or.inl h⟩⟩)
      · rcases lt_trichotomy (eIdx c₁.1) (eIdx c₂.1) with h | he | h
        · exact Or.inl (Or.inr ⟨ht, Or.inr ⟨hv, Or.inr ⟨hr, h⟩⟩⟩)
        · right; left
          have h1 : c₁.1 = c₂.1 := heIdx he
          have hr' : (weakRole orient v c₁.1 c₁.2).val = (weakRole orient v c₁.1 c₂.2).val := by
            unfold weakRoleScore at hr
            rw [h1] at hr ⊢
            have := (weakRole orient v c₂.1 c₁.2).isLt
            have := (weakRole orient v c₂.1 c₂.2).isLt
            omega
          have h2 : c₁.2 = c₂.2 := weakRole_inj orient v c₁.1 (Fin.ext hr')
          exact Prod.ext h1 h2
        · exact Or.inr (Or.inr (Or.inr ⟨ht.symm, Or.inr ⟨hv.symm, Or.inr ⟨hr.symm, h⟩⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨ht.symm, Or.inr ⟨hv.symm, Or.inl h⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨ht.symm, Or.inl h⟩))
  · exact Or.inr (Or.inr (Or.inl h))

/-- Fine-tuned Step 1 for `Max-fSRTI` (`main.tex:410-412`): the simpler 3-copy strict roommates
instance `I'` on `copyMultigraph I.graph Prod.fst`. -/
noncomputable def weakCopyInstance [Fintype E] (I : RoommatesInstance V E)
    (orient : E → V) {eIdx : E → ℕ} (heIdx : Function.Injective eIdx) :
    StrictRoommatesInstance V (E × Fin 3) where
  graph := copyMultigraph I.graph Prod.fst
  loopless := copyMultigraph_isLoopless I.loopless Prod.fst
  pref v c := ordRank (weakCopyLt I orient eIdx v) c
  pref_nonneg _ c _ := le_of_lt (ordRank_pos _ c)
  prefEmpty _ := 0
  prefEmpty_nonpos _ := le_refl 0
  pref_strict v _ _ _ _ hne :=
    ordRank_ne_of_ne (weakCopyLt_irrefl I orient eIdx v) (weakCopyLt_trans I orient eIdx v)
      (weakCopyLt_trich I orient heIdx v) hne
  prefEmpty_lt_pref _ c _ := ordRank_pos _ c

/-- Characterization of edge incidence in `weakCopyInstance`. -/
theorem weakCopyInstance_isLink [Fintype E] (I : RoommatesInstance V E)
    (orient : E → V) {eIdx : E → ℕ} (heIdx : Function.Injective eIdx)
    {c : E × Fin 3} {u w : V} :
    (weakCopyInstance I orient heIdx).graph.IsLink c u w ↔ I.graph.IsLink c.1 u w :=
  copyMultigraph_isLink I.graph Prod.fst c u w

/-- Characterization of the strict preference order in `weakCopyInstance`. -/
theorem weakCopyInstance_pref_lt_iff [Fintype E] (I : RoommatesInstance V E)
    (orient : E → V) {eIdx : E → ℕ} (heIdx : Function.Injective eIdx)
    (v : V) (c₁ c₂ : E × Fin 3) :
    (weakCopyInstance I orient heIdx).pref v c₁ < (weakCopyInstance I orient heIdx).pref v c₂ ↔
      weakCopyLt I orient eIdx v c₁ c₂ :=
  ordRank_lt_iff (weakCopyLt_irrefl I orient eIdx v) (weakCopyLt_trans I orient eIdx v)
    (weakCopyLt_trich I orient heIdx v) c₁ c₂

/-- **Theorem 2 Claim 1 (`main.tex:421-427`)**: the projection `M` of any stable half-matching `M'`
in `weakCopyInstance` is a weakly stable half-matching of `I`. -/
theorem weakCopy_projection_isWeaklyStable [Fintype E] (I : RoommatesInstance V E)
    (orient : E → V) {eIdx : E → ℕ} (heIdx : Function.Injective eIdx)
    {M' : E × Fin 3 → ℝ}
    (hM'_half : IsHalfMatching (weakCopyInstance I orient heIdx).graph M')
    (hM'_stab : (weakCopyInstance I orient heIdx).toRoommatesInstance.IsWeaklyStable M') :
    IsHalfMatching I.graph (metaProjection Prod.fst M') ∧
    I.IsWeaklyStable (metaProjection Prod.fst M') := by
  let M := metaProjection Prod.fst M'
  have hM_half : IsHalfMatching I.graph M := isHalfMatching_metaProjection I.graph Prod.fst hM'_half
  refine ⟨hM_half, hM_half.toFractional, fun e hblock => ?_⟩
  obtain ⟨hMe_lt, u, w, hlink, hpu, hpw⟩ := (I.isBlockingEdge_iff M e).mp hblock
  have hlink' : (weakCopyInstance I orient heIdx).graph.IsLink (e, 1) u w :=
    (copyMultigraph_isLink I.graph Prod.fst (e, 1) u w).mpr hlink
  have hM'lt : M' (e, 1) < 1 :=
    lt_of_le_of_lt (le_metaProjection Prod.fst hM'_half.toFractional.nonneg (e, 1)) hMe_lt
  have hcontra_at : ∀ z, IsSaturated (weakCopyInstance I orient heIdx).graph M' z →
      (∀ c, (weakCopyInstance I orient heIdx).graph.Inc c z → 0 < M' c →
        (weakCopyInstance I orient heIdx).pref z (e, 1) ≤
          (weakCopyInstance I orient heIdx).pref z c) →
      I.worstPref M z < I.pref z e → False := by
    intro z hsat_z hdom_z hpz
    have hsat_Mz : IsSaturated I.graph M z :=
      (isSaturated_metaProjection_iff I.graph Prod.fst M' z).mpr hsat_z
    obtain ⟨f, hf_inc, hf_pos, hf_val⟩ := I.exists_pos_edge_worstPref hM_half.toFractional hsat_Mz
    obtain ⟨⟨f', kf⟩, hf_eq, hM'f_pos⟩ :=
      (pos_metaProjection_iff Prod.fst hM'_half.toFractional.nonneg f).mp hf_pos
    dsimp only at hf_eq; subst hf_eq
    have hle := hdom_z (f', kf) ((copyMultigraph_inc I.graph Prod.fst _ z).mpr hf_inc) hM'f_pos
    have hlt : (weakCopyInstance I orient heIdx).pref z (f', kf) <
        (weakCopyInstance I orient heIdx).pref z (e, 1) := by
      rw [weakCopyInstance_pref_lt_iff]
      unfold weakCopyLt weakTier
      have hr1 : weakRole orient z e 1 = 1 := weakRole_one orient z e
      by_cases h2 : weakRole orient z f' kf = 2
      · left; simp [hr1, h2]
      · right; exact ⟨by simp [hr1, h2], Or.inl (by linarith)⟩
    exact not_lt_of_ge hle hlt
  rcases StrictRoommatesInstance.IsWeaklyStable.dominated_at_endpoint hM'_stab hlink' hM'lt with
    ⟨hsat_u, hdom_u⟩ | ⟨hsat_w, hdom_w⟩
  · exact hcontra_at u hsat_u hdom_u hpu
  · exact hcontra_at w hsat_w hdom_w hpw

/-- **Theorem 2 Claim 2 (`main.tex:429-443`)**: for any weakly stable half-matching `N`,
`matchingSize N ≤ (3 / 2) * matchingSize M`. -/
theorem claim_maxsrtisimple_approx_halfMatching [Fintype E] (I : RoommatesInstance V E)
    {orient : E → V} (horient : ∀ e, I.graph.Inc e (orient e))
    {eIdx : E → ℕ} (heIdx : Function.Injective eIdx)
    {M' : E × Fin 3 → ℝ}
    (hM'_half : IsHalfMatching (weakCopyInstance I orient heIdx).graph M')
    (hM'_stab : (weakCopyInstance I orient heIdx).toRoommatesInstance.IsWeaklyStable M')
    {N : E → ℝ} (hN_half : IsHalfMatching I.graph N) (hN_stab : I.IsWeaklyStable N) :
    matchingSize N ≤ (3 / 2 : ℝ) * matchingSize (metaProjection Prod.fst M') := by
  let M := metaProjection Prod.fst M'
  have hM_half : IsHalfMatching I.graph M := isHalfMatching_metaProjection I.graph Prod.fst hM'_half
  obtain ⟨M'', hM''_bip, hM''_card, hM''_edge, hM''_sat⟩ :=
    exists_doubleCoverMatching I.loopless hM_half
  obtain ⟨N'', hN''_bip, hN''_card, hN''_edge, _⟩ :=
    exists_doubleCoverMatching I.loopless hN_half
  by_contra hgt
  push Not at hgt
  have hcard_gt : 3 * M''.card < 2 * N''.card := by
    have hr : (3 * M''.card : ℝ) < (2 * N''.card : ℝ) := by
      have h1 : (M''.card : ℝ) = 2 * matchingSize M := hM''_card
      have h2 : (N''.card : ℝ) = 2 * matchingSize N := hN''_card
      linarith
    exact_mod_cast hr
  rcases bipartite_three_halves_or_short_component hM''_bip hN''_bip hcard_gt with
    ⟨u, w, huwN, hu_unm, hw_unm⟩ |
    ⟨v₁, v₂, v₃, v₄, heN, hfM, hgN, hv1_unm, hv4_unm, _, _⟩
  · obtain ⟨e, hlink, _⟩ := hN''_edge (u, w) huwN
    have hu_unsat : ¬ IsSaturated (weakCopyInstance I orient heIdx).graph M' u := fun hs =>
      hu_unm ((hM''_sat u).mp ((isSaturated_metaProjection_iff I.graph Prod.fst M' u).mpr hs)).1
    have hw_unsat : ¬ IsSaturated (weakCopyInstance I orient heIdx).graph M' w := fun hs =>
      hw_unm ((hM''_sat w).mp ((isSaturated_metaProjection_iff I.graph Prod.fst M' w).mpr hs)).2
    have hlink' : (weakCopyInstance I orient heIdx).graph.IsLink (e, 0) u w :=
      (copyMultigraph_isLink I.graph Prod.fst (e, 0) u w).mpr hlink
    have hM'lt : M' (e, 0) < 1 := by
      have hu_u : IsUnsaturated (weakCopyInstance I orient heIdx).graph M' u :=
        (hM'_half.toFractional.isUnsaturated_iff_not_isSaturated u).mpr hu_unsat
      have hle : M' (e, 0) ≤ vertexLoad (weakCopyInstance I orient heIdx).graph M' u := by
        rw [vertexLoad_eq]
        exact Finset.single_le_sum (fun c _ => hM'_half.toFractional.nonneg c)
          ((mem_incEdges _).mpr (inc_left_of_isLink hlink'))
      linarith [(isUnsaturated_iff _ _ _).mp hu_u]
    rcases StrictRoommatesInstance.IsWeaklyStable.dominated_at_endpoint hM'_stab hlink' hM'lt with
      ⟨hs, _⟩ | ⟨hs, _⟩
    · exact hu_unsat hs
    · exact hw_unsat hs
  · obtain ⟨e, hle, hNe_pos⟩ := hN''_edge (v₁, v₂) heN
    obtain ⟨f, hlf, hMf_pos⟩ := hM''_edge (v₃, v₂) hfM
    obtain ⟨g, hlg, hNg_pos⟩ := hN''_edge (v₃, v₄) hgN
    dsimp only at hle hlf hlg
    have hv1_unsat : ¬ IsSaturated (weakCopyInstance I orient heIdx).graph M' v₁ := fun hs =>
      hv1_unm ((hM''_sat v₁).mp ((isSaturated_metaProjection_iff I.graph Prod.fst M' v₁).mpr hs)).1
    have hv4_unsat : ¬ IsSaturated (weakCopyInstance I orient heIdx).graph M' v₄ := fun hs =>
      hv4_unm ((hM''_sat v₄).mp ((isSaturated_metaProjection_iff I.graph Prod.fst M' v₄).mpr hs)).2
    obtain ⟨⟨f', kf⟩, hf_eq, hM'f_pos⟩ :=
      (pos_metaProjection_iff Prod.fst hM'_half.toFractional.nonneg f).mp hMf_pos
    dsimp only at hf_eq; subst hf_eq
    obtain ⟨ke, hke_v2, _⟩ := exists_weakCopy_best I.loopless horient hle.symm
    have hle' : (weakCopyInstance I orient heIdx).graph.IsLink (e, ke) v₂ v₁ :=
      (copyMultigraph_isLink I.graph Prod.fst (e, ke) v₂ v₁).mpr hle.symm
    have hM'e_lt : M' (e, ke) < 1 := by
      have hv1_u : IsUnsaturated (weakCopyInstance I orient heIdx).graph M' v₁ :=
        (hM'_half.toFractional.isUnsaturated_iff_not_isSaturated v₁).mpr hv1_unsat
      have hle_load : M' (e, ke) ≤ vertexLoad (weakCopyInstance I orient heIdx).graph M' v₁ := by
        rw [vertexLoad_eq]
        exact Finset.single_le_sum (fun c _ => hM'_half.toFractional.nonneg c)
          ((mem_incEdges _).mpr (inc_right_of_isLink hle'))
      linarith [(isUnsaturated_iff _ _ _).mp hv1_u]
    have hdom_v2 : (weakCopyInstance I orient heIdx).pref v₂ (e, ke) ≤
        (weakCopyInstance I orient heIdx).pref v₂ (f', kf) := by
      rcases StrictRoommatesInstance.IsWeaklyStable.dominated_at_endpoint hM'_stab hle' hM'e_lt with
        ⟨_, hdom⟩ | ⟨hs, _⟩
      · exact hdom (f', kf)
          ((copyMultigraph_inc I.graph Prod.fst _ v₂).mpr (inc_right_of_isLink hlf)) hM'f_pos
      · exact absurd hs hv1_unsat
    obtain ⟨kg, hkg_v3, _⟩ := exists_weakCopy_best I.loopless horient hlg
    have hlg' : (weakCopyInstance I orient heIdx).graph.IsLink (g, kg) v₃ v₄ :=
      (copyMultigraph_isLink I.graph Prod.fst (g, kg) v₃ v₄).mpr hlg
    have hM'g_lt : M' (g, kg) < 1 := by
      have hv4_u : IsUnsaturated (weakCopyInstance I orient heIdx).graph M' v₄ :=
        (hM'_half.toFractional.isUnsaturated_iff_not_isSaturated v₄).mpr hv4_unsat
      have hle_load : M' (g, kg) ≤ vertexLoad (weakCopyInstance I orient heIdx).graph M' v₄ := by
        rw [vertexLoad_eq]
        exact Finset.single_le_sum (fun c _ => hM'_half.toFractional.nonneg c)
          ((mem_incEdges _).mpr (inc_right_of_isLink hlg'))
      linarith [(isUnsaturated_iff _ _ _).mp hv4_u]
    have hdom_v3 : (weakCopyInstance I orient heIdx).pref v₃ (g, kg) ≤
        (weakCopyInstance I orient heIdx).pref v₃ (f', kf) := by
      rcases StrictRoommatesInstance.IsWeaklyStable.dominated_at_endpoint hM'_stab hlg' hM'g_lt with
        ⟨_, hdom⟩ | ⟨hs, _⟩
      · exact hdom (f', kf)
          ((copyMultigraph_inc I.graph Prod.fst _ v₃).mpr (inc_left_of_isLink hlf)) hM'f_pos
      · exact absurd hs hv4_unsat
    have hne2_v2 : weakRole orient v₂ f' kf ≠ 2 := by
      intro h2
      have hlt : (weakCopyInstance I orient heIdx).pref v₂ (f', kf) <
          (weakCopyInstance I orient heIdx).pref v₂ (e, ke) := by
        rw [weakCopyInstance_pref_lt_iff]
        unfold weakCopyLt weakTier; left; simp [hke_v2, h2]
      exact not_lt_of_ge hdom_v2 hlt
    have hne2_v3 : weakRole orient v₃ f' kf ≠ 2 := by
      intro h2
      have hlt : (weakCopyInstance I orient heIdx).pref v₃ (f', kf) <
          (weakCopyInstance I orient heIdx).pref v₃ (g, kg) := by
        rw [weakCopyInstance_pref_lt_iff]
        unfold weakCopyLt weakTier; left; simp [hkg_v3, h2]
      exact not_lt_of_ge hdom_v3 hlt
    have hsum2 := weakRole_sum_eq_two I.loopless horient hlf kf
    have hr_v2 : weakRole orient v₂ f' kf = 1 := by
      have h1 : (weakRole orient v₂ f' kf).val ≠ 2 := fun h => hne2_v2 (Fin.ext h)
      have h2 : (weakRole orient v₃ f' kf).val ≠ 2 := fun h => hne2_v3 (Fin.ext h)
      have := (weakRole orient v₂ f' kf).isLt
      have := (weakRole orient v₃ f' kf).isLt
      exact Fin.ext (by omega)
    have hr_v3 : weakRole orient v₃ f' kf = 1 := by
      have h1 : (weakRole orient v₂ f' kf).val = 1 := by rw [hr_v2]; rfl
      exact Fin.ext (by omega)
    have hlt_v2 : I.pref v₂ e < I.pref v₂ f' := by
      by_contra hge
      push Not at hge
      have hlt : (weakCopyInstance I orient heIdx).pref v₂ (f', kf) <
          (weakCopyInstance I orient heIdx).pref v₂ (e, ke) := by
        rw [weakCopyInstance_pref_lt_iff]
        unfold weakCopyLt weakTier weakRoleScore
        right; refine ⟨by simp [hke_v2, hr_v2], ?_⟩
        by_cases heq : I.pref v₂ f' = I.pref v₂ e
        · right; refine ⟨heq, Or.inl ?_⟩; simp [hke_v2, hr_v2]
        · left; exact lt_of_le_of_ne hge heq
      exact not_lt_of_ge hdom_v2 hlt
    have hlt_v3 : I.pref v₃ g < I.pref v₃ f' := by
      by_contra hge
      push Not at hge
      have hlt : (weakCopyInstance I orient heIdx).pref v₃ (f', kf) <
          (weakCopyInstance I orient heIdx).pref v₃ (g, kg) := by
        rw [weakCopyInstance_pref_lt_iff]
        unfold weakCopyLt weakTier weakRoleScore
        right; refine ⟨by simp [hkg_v3, hr_v3], ?_⟩
        by_cases heq : I.pref v₃ f' = I.pref v₃ g
        · right; refine ⟨heq, Or.inl ?_⟩; simp [hkg_v3, hr_v3]
        · left; exact lt_of_le_of_ne hge heq
      exact not_lt_of_ge hdom_v3 hlt
    have hne_fe : f' ≠ e := fun h => by subst h; exact lt_irrefl _ hlt_v2
    have hNf_lt : N f' < 1 :=
      hN_half.toFractional.lt_one_of_pos_other_edge
        (inc_right_of_isLink hlf) (inc_right_of_isLink hle) hne_fe hNe_pos
    have hwp_v2 := I.worstPref_le_of_pos hN_half.toFractional (inc_right_of_isLink hle) hNe_pos
    have hwp_v3 := I.worstPref_le_of_pos hN_half.toFractional (inc_left_of_isLink hlg) hNg_pos
    exact hN_stab.no_blocking f'
      ((I.isBlockingEdge_iff N f').mpr ⟨hNf_lt, v₃, v₂, hlf, by linarith, by linarith⟩)

/-- **Theorem 2 (parameterized, `thm:maxsrtisimple`, `main.tex:414-416`)**: the projection `M` of
ANY stable half-matching `M'` of `weakCopyInstance` is a weakly stable half-matching achieving a
`3/2`-approximation against EVERY weakly stable fractional-matching `N`. -/
theorem thm_maxsrtisimple_of_stable [Finite V] [Fintype E] (I : RoommatesInstance V E)
    {orient : E → V} (horient : ∀ e, I.graph.Inc e (orient e))
    {eIdx : E → ℕ} (heIdx : Function.Injective eIdx)
    {M' : E × Fin 3 → ℝ}
    (hM'_half : IsHalfMatching (weakCopyInstance I orient heIdx).graph M')
    (hM'_stab : (weakCopyInstance I orient heIdx).toRoommatesInstance.IsWeaklyStable M') :
    IsHalfMatching I.graph (metaProjection Prod.fst M') ∧
    I.IsWeaklyStable (metaProjection Prod.fst M') ∧
    ∀ N : E → ℝ, I.IsWeaklyStable N →
      matchingSize N ≤ (3 / 2 : ℝ) * matchingSize (metaProjection Prod.fst M') := by
  obtain ⟨hM_half, hM_stab⟩ := weakCopy_projection_isWeaklyStable I orient heIdx hM'_half hM'_stab
  refine ⟨hM_half, hM_stab, fun N hN => ?_⟩
  obtain ⟨H, hH_half, hH_stab, hNH⟩ := exists_halfMatching_weaklyStable_ge I hN
  exact le_trans hNH
    (claim_maxsrtisimple_approx_halfMatching I horient heIdx hM'_half hM'_stab hH_half hH_stab)

/-- **Theorem 2 (`thm:maxsrtisimple`, `main.tex:414-416`)**: every finite `Max-fSRTI` instance
admits a weakly stable half-matching `M` (constructed by the simpler 3-copy meta-algorithm)
achieving a `3/2`-approximation to the maximum size of any weakly stable fractional-matching. -/
theorem thm_maxsrtisimple [Finite V] [Fintype E] (I : RoommatesInstance V E) :
    ∃ M : E → ℝ, IsHalfMatching I.graph M ∧ I.IsWeaklyStable M ∧
      ∀ N : E → ℝ, I.IsWeaklyStable N → matchingSize N ≤ (3 / 2 : ℝ) * matchingSize M := by
  classical
  let orient : E → V := fun e => (I.graph.exists_isLink e).choose
  have horient : ∀ e, I.graph.Inc e (orient e) := fun e =>
    inc_left_of_isLink (I.graph.exists_isLink e).choose_spec.choose_spec
  let eIdx : E → ℕ := fun e => (Fintype.equivFin E e).val
  have heIdx : Function.Injective eIdx := fun e₁ e₂ h =>
    (Fintype.equivFin E).injective (Fin.ext h)
  let I' := weakCopyInstance I orient heIdx
  exact ⟨metaProjection Prod.fst (tanHalfMatching I'),
    thm_maxsrtisimple_of_stable I horient heIdx
      (tanHalfMatching_isHalfMatching I') (tanHalfMatching_isWeaklyStable I')⟩

end MaxSRTISimple

end Papers.arxiv_2409_16173
