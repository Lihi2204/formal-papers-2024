module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Mushkarov, Nikolai Nikolov, Pascal J.
   Thomas, "Lipschitzness of the width and diameter functions of convex bodies in $\mathbb
   R^n$", arXiv:2406.12537, https://arxiv.org/abs/2406.12537. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12537.PolePrismParity

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Topological Degree and Antipodal Alignment for Inward Sphere Maps

Formalizes the Borsuk–Ulam / degree-theoretic antipodal alignment lemma used in the interior
pole-diameter duality proof of Section 3 (*Dual approach to $\omega_K$*) of Mushkarov, Nikolov,
and Thomas (*Lipschitzness of the width and diameter functions of convex bodies in $\mathbb{R}^n$*,
`arXiv:2406.12537`):

* `exists_antipodal_of_inner_pos`: any continuous map $f : S^m \to S^m$ satisfying
  $\langle f(s), s \rangle > 0$ for every $s \in S^m$ maps at least one pair of antipodal points
  $s, -s \in S^m$ to antipodal images $f(-s) = -f(s)$.

## Main declarations

* `Papers.arxiv_2406_12537.exists_antipodal_of_inner_pos`

## Source correspondence

* `main.tex` (`arXiv:2406.12537`, Section 3, lines 476–480):
  - Topological antipodal alignment for outward/inward sphere maps
    (`exists_antipodal_of_inner_pos`).

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2406_12537

/-! ### Homotopy from the identity to an even map for inward sphere self-maps -/

section InwardSphereMaps

private lemma unit_smul_norm_sd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']

private lemma antipodePt_eq_smul {m : ℕ} (s : AntipodalSphere (m + 1)) :
    antipodePt s = Multiplicative.ofAdd (1 : ZMod 2) • s :=
  Subtype.ext (by simp [antipodePt_val])

private lemma continuous_antipodePt {m : ℕ} : Continuous (antipodePt (m := m)) := by
  have heq : (antipodePt (m := m)) = fun s ↦ Multiplicative.ofAdd (1 : ZMod 2) • s :=
    funext antipodePt_eq_smul
  rw [heq]
  exact continuous_const_smul (Multiplicative.ofAdd (1 : ZMod 2))

private noncomputable def inwardHomotopyVec {m : ℕ}
    (f : AntipodalSphere (m + 1) → AntipodalSphere (m + 1))
    (t : ℝ) (s : AntipodalSphere (m + 1)) : EuclideanSpace ℝ (Fin (m + 1)) :=
  if t ≤ 1 / 2 then
    (1 - 2 * t) • s.1 + (2 * t) • (f s).1
  else
    (f s).1 + (2 * t - 1) • (f (antipodePt s)).1

private noncomputable def inwardHomotopySphere {m : ℕ}
    (f : AntipodalSphere (m + 1) → AntipodalSphere (m + 1))
    (hw_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s : AntipodalSphere (m + 1),
      inwardHomotopyVec f t s ≠ 0)
    (t : Set.Icc (0 : ℝ) 1) (s : AntipodalSphere (m + 1)) : AntipodalSphere (m + 1) :=
  ⟨‖inwardHomotopyVec f t.1 s‖⁻¹ • inwardHomotopyVec f t.1 s,
    mem_sphere_zero_iff_norm.mpr (unit_smul_norm_sd (hw_ne t.1 t.2 s))⟩

private noncomputable def inwardHomotopyExt {m : ℕ}
    (f : AntipodalSphere (m + 1) → AntipodalSphere (m + 1))
    (p : ℝ × EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin (m + 1)) :=
  @dite _ (p.2 ∈ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) (Classical.propDecidable _)
    (fun hp ↦ ‖inwardHomotopyVec f p.1 ⟨p.2, hp⟩‖⁻¹ • inwardHomotopyVec f p.1 ⟨p.2, hp⟩)
    (fun _ ↦ 0)

/-- Any continuous self-map `f : AntipodalSphere (m + 1) → AntipodalSphere (m + 1)` with
`0 < inner ℝ (f s).1 s.1` for every `s` maps at least one antipodal pair to an antipodal pair. -/
theorem exists_antipodal_of_inner_pos {m : ℕ}
    {f : AntipodalSphere (m + 1) → AntipodalSphere (m + 1)} (hf_cont : Continuous f)
    (hf_pos : ∀ s : AntipodalSphere (m + 1), 0 < inner ℝ (f s).1 s.1) :
    ∃ s : AntipodalSphere (m + 1),
      (f (Multiplicative.ofAdd (1 : ZMod 2) • s)).1 = -(f s).1 := by
  classical
  by_contra hno
  push Not at hno
  have hsum_ne : ∀ s : AntipodalSphere (m + 1), (f s).1 + (f (antipodePt s)).1 ≠ 0 := by
    intro s h0
    rw [antipodePt_eq_smul] at h0
    exact hno s (eq_neg_of_add_eq_zero_right h0)
  have hw_cont : Continuous (fun p : ℝ × AntipodalSphere (m + 1) ↦
      inwardHomotopyVec f p.1 p.2) := by
    refine Continuous.if_le
      (((continuous_const.sub (continuous_const.mul continuous_fst)).smul
          (continuous_subtype_val.comp continuous_snd)).add
        ((continuous_const.mul continuous_fst).smul
          (continuous_subtype_val.comp (hf_cont.comp continuous_snd))))
      ((continuous_subtype_val.comp (hf_cont.comp continuous_snd)).add
        (((continuous_const.mul continuous_fst).sub continuous_const).smul
          (continuous_subtype_val.comp
            (hf_cont.comp (continuous_antipodePt.comp continuous_snd)))))
      continuous_fst continuous_const ?_
    intro p hp
    change p.1 = 1 / 2 at hp
    rw [hp]
    norm_num
  have hw_ne : ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → ∀ (s : AntipodalSphere (m + 1)),
      inwardHomotopyVec f t s ≠ 0 := by
    intro t ht s
    dsimp only [inwardHomotopyVec]
    split_ifs with ht_half
    · intro h0
      have hinner : inner ℝ ((1 - 2 * t) • s.1 + (2 * t) • (f s).1) s.1 = 0 := by
        rw [h0, inner_zero_left]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp s.2] at hinner
      have ht0 : 0 ≤ t := ht.1
      have hpos1 : 0 ≤ 1 - 2 * t := by linarith
      have hpos2 : 0 ≤ (2 * t) * inner ℝ (f s).1 s.1 :=
        mul_nonneg (by linarith) (hf_pos s).le
      by_cases ht_eq : t = 0
      · rw [ht_eq] at hinner; norm_num at hinner
      · have hpos2' : 0 < (2 * t) * inner ℝ (f s).1 s.1 :=
          mul_pos (by linarith [lt_of_le_of_ne ht0 (Ne.symm ht_eq)]) (hf_pos s)
        linarith
    · push Not at ht_half
      have ht1 : t ≤ 1 := ht.2
      by_cases hteq1 : t = 1
      · intro h0
        rw [hteq1] at h0
        norm_num at h0
        exact hsum_ne s h0
      · intro h0
        have heq : (f s).1 = -((2 * t - 1) • (f (antipodePt s)).1) :=
          eq_neg_of_add_eq_zero_left h0
        have hnorm := congrArg norm heq
        rw [mem_sphere_zero_iff_norm.mp (f s).2, norm_neg, norm_smul,
          mem_sphere_zero_iff_norm.mp (f (antipodePt s)).2, mul_one,
          Real.norm_of_nonneg (by linarith)] at hnorm
        linarith [lt_of_le_of_ne ht1 hteq1]
  let H := inwardHomotopySphere f hw_ne
  have hΦ_eq : ∀ (t : Set.Icc (0 : ℝ) 1) (s : AntipodalSphere (m + 1)),
      inwardHomotopyExt f (t.1, s.1) = (H t s).1 := by
    intro t s
    dsimp only [inwardHomotopyExt, H, inwardHomotopySphere]
    split_ifs with hp
    · rfl
    · exact False.elim (hp s.2)
  have hΦ_contOn : ContinuousOn (inwardHomotopyExt f)
      (Set.Icc (0 : ℝ) 1 ×ˢ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) := by
    let ψ : (Set.Icc (0 : ℝ) 1 ×ˢ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) →
        EuclideanSpace ℝ (Fin (m + 1)) := fun q ↦
      inwardHomotopyVec f q.1.1 ⟨q.1.2, q.2.2⟩
    have hψ_cont : Continuous ψ := by
      have harg : Continuous (fun q :
          (Set.Icc (0 : ℝ) 1 ×ˢ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) ↦
          (q.1.1, (⟨q.1.2, q.2.2⟩ : AntipodalSphere (m + 1)))) :=
        (continuous_fst.comp continuous_subtype_val).prodMk
          (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) fun q ↦ q.2.2)
      exact hw_cont.comp harg
    have hψ_ne : ∀ q : (Set.Icc (0 : ℝ) 1 ×ˢ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1),
        ψ q ≠ 0 := fun q ↦ hw_ne q.1.1 q.2.1 ⟨q.1.2, q.2.2⟩
    have hnorm_cont : Continuous (fun q ↦ ‖ψ q‖⁻¹ • ψ q) :=
      (hψ_cont.norm.inv₀ fun q ↦ norm_ne_zero_iff.mpr (hψ_ne q)).smul hψ_cont
    rw [continuousOn_iff_continuous_domRestrict]
    refine hnorm_cont.congr fun q ↦ ?_
    dsimp only [Set.domRestrict, inwardHomotopyExt, ψ]
    split_ifs with hp
    · rfl
    · exact False.elim (hp q.2.2)
  have hprod_comp : IsCompact
      (Set.Icc (0 : ℝ) 1 ×ˢ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    isCompact_Icc.prod (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (hprod_comp.uniformContinuousOn_of_continuous hΦ_contOn)
    (1 / ((m + 1 : ℕ) : ℝ)) (div_pos one_pos (Nat.cast_pos.mpr (Nat.succ_pos m)))
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (1 / δ)
  let Kst : ℕ := max K₀ 1
  have hKst_pos : (0 : ℝ) < Kst := Nat.cast_pos.mpr (by omega)
  have h1K_lt : 1 / (Kst : ℝ) < δ := by
    rw [div_lt_iff₀ hKst_pos]
    have hlt := (div_lt_iff₀ hδ_pos).mp (hK₀.trans_le (Nat.cast_le.mpr (le_max_left K₀ 1)))
    linarith
  let Kcube : Set (Fin m → ℝ) := Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (-1 : ℝ) 1)
  have hKcube : IsCompact Kcube := isCompact_univ_pi (fun _ ↦ isCompact_Icc)
  obtain ⟨δ_c, hδc_pos, hδc⟩ := Metric.uniformContinuousOn_iff.mp
    (hKcube.uniformContinuousOn_of_continuous
      (continuous_subtype_val.comp (AntipodalSphere.continuous_cubeToSphere m)).continuousOn)
    δ hδ_pos
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / δ_c)
  let N' : ℕ := max M₀ 1
  have hN' : 1 ≤ N' := le_max_right M₀ 1
  have hN'_pos : (0 : ℝ) < N' := Nat.cast_pos.mpr (by omega)
  have h1N'_lt : 1 / (N' : ℝ) < δ_c := by
    rw [div_lt_iff₀ hN'_pos]
    have hlt := (div_lt_iff₀ hδc_pos).mp (hM₀.trans_le (Nat.cast_le.mpr (le_max_left M₀ 1)))
    linarith
  have hgrid_close : ∀ x₁ x₂ : Fin m → ℤ,
      (∀ c, -(N' : ℤ) ≤ x₁ c ∧ x₁ c ≤ N') → (∀ c, -(N' : ℤ) ≤ x₂ c ∧ x₂ c ≤ N') →
      (∀ c, |x₁ c - x₂ c| ≤ 1) →
      ‖(AntipodalSphere.cubeToSphere m (AntipodalSphere.scaleGrid hN' x₁)).1 -
        (AntipodalSphere.cubeToSphere m (AntipodalSphere.scaleGrid hN' x₂)).1‖ < δ ∧
      ‖(antipodePt (AntipodalSphere.cubeToSphere m (AntipodalSphere.scaleGrid hN' x₁))).1 -
        (antipodePt (AntipodalSphere.cubeToSphere m (AntipodalSphere.scaleGrid hN' x₂))).1‖ <
        δ := by
    intro x₁ x₂ hx₁ hx₂ hdiff
    have hmemK : ∀ x : Fin m → ℤ, (∀ c, -(N' : ℤ) ≤ x c ∧ x c ≤ N') →
        AntipodalSphere.scaleGrid hN' x ∈ Kcube :=
      fun x hx c _ ↦
        ⟨(le_div_iff₀ hN'_pos).mpr (by linarith [(by exact_mod_cast (hx c).1 : -(N' : ℝ) ≤ x c)]),
         (div_le_iff₀ hN'_pos).mpr (by linarith [(by exact_mod_cast (hx c).2 : (x c : ℝ) ≤ N')])⟩
    have hd_u : dist (AntipodalSphere.scaleGrid hN' x₁)
        (AntipodalSphere.scaleGrid hN' x₂) < δ_c := by
      rcases m with _ | d
      · have heq : AntipodalSphere.scaleGrid hN' x₁ = AntipodalSphere.scaleGrid hN' x₂ := by
          ext c; exact c.elim0
        rw [heq, dist_self]; exact hδc_pos
      · rw [dist_pi_lt_iff hδc_pos]
        intro c
        calc dist (AntipodalSphere.scaleGrid hN' x₁ c) (AntipodalSphere.scaleGrid hN' x₂ c)
            = |(x₁ c : ℝ) - (x₂ c : ℝ)| / (N' : ℝ) := by
              simp [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hN'_pos]
          _ ≤ 1 / (N' : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hdiff c) hN'_pos.le
          _ < δ_c := h1N'_lt
    have hd_s : ‖(AntipodalSphere.cubeToSphere m (AntipodalSphere.scaleGrid hN' x₁)).1 -
        (AntipodalSphere.cubeToSphere m (AntipodalSphere.scaleGrid hN' x₂)).1‖ < δ := by
      have h0 := hδc _ (hmemK x₁ hx₁) _ (hmemK x₂ hx₂) hd_u
      rw [dist_eq_norm] at h0
      exact h0
    refine ⟨hd_s, ?_⟩
    rw [antipodePt_val, antipodePt_val, sub_neg_eq_add, neg_add_eq_sub, norm_sub_rev]
    exact hd_s
  let t0 : Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  let t1 : Set.Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
  have hH0 : H t0 = id := by
    ext s i : 2
    have hw0 : inwardHomotopyVec f t0.1 s = s.1 := by
      dsimp only [inwardHomotopyVec, t0]; norm_num
    change (‖inwardHomotopyVec f t0.1 s‖⁻¹ • inwardHomotopyVec f t0.1 s) i = s.1 i
    rw [hw0, mem_sphere_zero_iff_norm.mp s.2, inv_one, one_smul]
  have hH1_even : ∀ s : AntipodalSphere (m + 1), H t1 (antipodePt s) = H t1 s := by
    intro s
    apply Subtype.ext
    have hw1 : ∀ u : AntipodalSphere (m + 1),
        inwardHomotopyVec f t1.1 u = (f u).1 + (f (antipodePt u)).1 := by
      intro u; dsimp only [inwardHomotopyVec, t1]; norm_num
    have hw1_eq : inwardHomotopyVec f t1.1 (antipodePt s) = inwardHomotopyVec f t1.1 s := by
      rw [hw1, hw1, antipodePt_involutive]
      exact add_comm _ _
    change ‖inwardHomotopyVec f t1.1 (antipodePt s)‖⁻¹ •
        inwardHomotopyVec f t1.1 (antipodePt s) =
      ‖inwardHomotopyVec f t1.1 s‖⁻¹ • inwardHomotopyVec f t1.1 s
    rw [hw1_eq]
  let tj : ℕ → Set.Icc (0 : ℝ) 1 := fun j ↦
    ⟨min 1 ((j : ℝ) / (Kst : ℝ)),
      ⟨le_min zero_le_one (div_nonneg (Nat.cast_nonneg j) hKst_pos.le), min_le_left _ _⟩⟩
  have hconst_j : ∀ j : ℕ, twoHemiParitySum (H (tj j)) hN' = twoHemiParitySum (H t0) hN' := by
    intro j
    induction j with
    | zero =>
      have ht0 : tj 0 = t0 := Subtype.ext (by simp [tj, t0])
      rw [ht0]
    | succ j ih =>
      rw [← ih]
      refine twoHemiParitySum_eq_of_norm_sub_lt hN' ?_
      intro x₁ x₂ hx₁ hx₂ hdiff a₁ a₂
      have hstep_t : |(tj (j + 1)).1 - (tj j).1| < δ := by
        have h1 : (tj j).1 ≤ (tj (j + 1)).1 := by
          dsimp only [tj]
          exact min_le_min le_rfl (div_le_div_of_nonneg_right
            (Nat.cast_le.mpr (Nat.le_succ j)) hKst_pos.le)
        have h2 : (tj (j + 1)).1 - (tj j).1 ≤ 1 / (Kst : ℝ) := by
          dsimp only [tj]
          by_cases hle : ((j + 1 : ℕ) : ℝ) / (Kst : ℝ) ≤ 1
          · have hle' : (j : ℝ) / (Kst : ℝ) ≤ 1 :=
              (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ j))
                hKst_pos.le).trans hle
            rw [min_eq_right hle, min_eq_right hle', ← sub_div]
            push_cast
            ring_nf
            exact le_rfl
          · push Not at hle
            rw [min_eq_left hle.le]
            by_cases hle' : (j : ℝ) / (Kst : ℝ) ≤ 1
            · rw [min_eq_right hle']
              have hgt : 1 < ((j : ℝ) + 1) / (Kst : ℝ) := by push_cast at hle; exact hle
              have hlt_k : (Kst : ℝ) < (j : ℝ) + 1 := (one_lt_div hKst_pos).mp hgt
              have hsub1 : 1 - (j : ℝ) / (Kst : ℝ) = ((Kst : ℝ) - (j : ℝ)) / (Kst : ℝ) := by
                field_simp [hKst_pos.ne']
              rw [hsub1]
              exact div_le_div_of_nonneg_right (by linarith) hKst_pos.le
            · push Not at hle'
              rw [min_eq_left hle'.le, sub_self]
              exact div_nonneg zero_le_one hKst_pos.le
        rw [abs_of_nonneg (sub_nonneg.mpr h1)]
        exact h2.trans_lt h1K_lt
      have hclose_pair : ∀ (u₁ u₂ : Set.Icc (0 : ℝ) 1) (s₁ s₂ : AntipodalSphere (m + 1)),
          |u₁.1 - u₂.1| < δ → ‖s₁.1 - s₂.1‖ < δ →
          ‖(H u₁ s₁).1 - (H u₂ s₂).1‖ < 1 / ((m + 1 : ℕ) : ℝ) := by
        intro u₁ u₂ s₁ s₂ hdu hds
        have hp := hδ (u₁.1, s₁.1) ⟨u₁.2, s₁.2⟩ (u₂.1, s₂.1) ⟨u₂.2, s₂.2⟩
          (by rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]; exact max_lt hdu hds)
        rw [dist_eq_norm, hΦ_eq u₁ s₁, hΦ_eq u₂ s₂] at hp
        exact hp
      obtain ⟨hd1, hd2⟩ := hgrid_close x₁ x₂ hx₁ hx₂ hdiff
      set s₁ := AntipodalSphere.cubeToSphere m (AntipodalSphere.scaleGrid hN' x₁)
      set s₂ := AntipodalSphere.cubeToSphere m (AntipodalSphere.scaleGrid hN' x₂)
      have ha11 := hclose_pair (tj j) (tj j) s₁ s₂ (by simp [hδ_pos]) hd1
      have ha12 := hclose_pair (tj j) (tj (j + 1)) s₁ s₂ (by rw [abs_sub_comm]; exact hstep_t) hd1
      have ha21 := hclose_pair (tj (j + 1)) (tj j) s₁ s₂ hstep_t hd1
      have ha22 := hclose_pair (tj (j + 1)) (tj (j + 1)) s₁ s₂ (by simp [hδ_pos]) hd1
      have hb11 := hclose_pair (tj j) (tj j) (antipodePt s₁) (antipodePt s₂)
        (by simp [hδ_pos]) hd2
      have hb12 := hclose_pair (tj j) (tj (j + 1)) (antipodePt s₁) (antipodePt s₂)
        (by rw [abs_sub_comm]; exact hstep_t) hd2
      have hb21 := hclose_pair (tj (j + 1)) (tj j) (antipodePt s₁) (antipodePt s₂) hstep_t hd2
      have hb22 := hclose_pair (tj (j + 1)) (tj (j + 1)) (antipodePt s₁) (antipodePt s₂)
        (by simp [hδ_pos]) hd2
      refine ⟨?_, ?_⟩
      · cases a₁ <;> cases a₂ <;> assumption
      · cases a₁ <;> cases a₂ <;> assumption
  have htK : tj Kst = t1 := Subtype.ext (by simp [tj, t1, div_self hKst_pos.ne'])
  have h1_eq_0 : twoHemiParitySum (H t0) hN' = twoHemiParitySum (H t1) hN' := by
    rw [← htK, hconst_j Kst]
  have hval0 : twoHemiParitySum (H t0) hN' = 1 := by
    rw [hH0]
    refine twoHemiParitySum_id hN' fun x₁ x₂ hx₁ hx₂ hdiff hcoord ↦ ?_
    refine AntipodalSphere.sphereLabelSign_eq_of_norm_sub_lt (Nat.succ_pos m) ?_ hcoord
    have hd := (hgrid_close x₁ x₂ hx₁ hx₂ hdiff).1
    have hp := hδ
      (t0.1, (AntipodalSphere.cubeToSphere m (AntipodalSphere.scaleGrid hN' x₁)).1)
      ⟨t0.2, (AntipodalSphere.cubeToSphere m (AntipodalSphere.scaleGrid hN' x₁)).2⟩
      (t0.1, (AntipodalSphere.cubeToSphere m (AntipodalSphere.scaleGrid hN' x₂)).1)
      ⟨t0.2, (AntipodalSphere.cubeToSphere m (AntipodalSphere.scaleGrid hN' x₂)).2⟩
      (by rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
          exact max_lt (by simp [hδ_pos]) hd)
    rw [dist_eq_norm, hΦ_eq, hΦ_eq, hH0] at hp
    exact hp
  have hval1 : twoHemiParitySum (H t1) hN' = 0 :=
    twoHemiParitySum_eq_zero_of_even hH1_even hN'
  exact one_ne_zero (hval0.symm.trans (h1_eq_0.trans hval1))

end InwardSphereMaps

end Papers.arxiv_2406_12537
