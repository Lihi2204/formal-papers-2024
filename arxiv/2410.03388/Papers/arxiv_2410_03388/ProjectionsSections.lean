module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Tetenov, Dmitry Drozdov, "On the
   intersection of fractal cubes", arXiv:2410.03388, https://arxiv.org/abs/2410.03388. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03388.CubeBoundary

/-!
# Projections and $\bm{\alpha}$-Sections of Fractal Cubes (Section 2.1)

This module formalizes Subsection 2.1 of Tetenov and Drozdov (`arXiv:2410.03388`):
1. Lemma `lem1`: $\mathrm{pr}'_{\bm{\alpha}}(K_D) = K_{\mathrm{pr}'_{\bm{\alpha}}(D)}$.
2. Proposition `c0inK`: characterization of fixed points $c_0 = d_0/(n-1)$ in
   $S_{i_1 \dots i_p}(P^k)$ and in $K_D$.
3. Proposition `prop:2`: explicit counterexample to the literal misprint
   $(\sigma_0 + P_{\bm{\alpha}}) \cap K$ together with the sharp repair using
   $\sigma_0 + P^0_{\bm{\alpha}}$.
-/

open Set Metric

namespace Papers.arxiv_2410_03388

public section

private lemma faceCompProjInt_eq {k : ℕ} (α : FaceCode k) (d : Fin k → ℤ) (i : Fin k) :
    faceCompProjInt α d i = if α.val i = 0 then 0 else d i := rfl

/-! ### Helper Monotonicity for Fractal Cubes -/

theorem fractalCube_mono {k n : ℕ} (hn : 2 ≤ n) {D₁ D₂ : Finset (Fin k → ℤ)}
    (h12 : D₁ ⊆ D₂) (hD₂ : IsDigitSet n D₂) :
    fractalCube n D₁ ⊆ fractalCube n D₂ := by
  have hD₁ : IsDigitSet n D₁ := isDigitSet_iff.mpr fun d hd ↦ isDigitSet_iff.mp hD₂ d (h12 hd)
  rw [fractalCube_eq_iInter_digitOp hn hD₁, fractalCube_eq_iInter_digitOp hn hD₂]
  refine iInter_mono fun p ↦ ?_
  induction p with
  | zero => exact Subset.rfl
  | succ p ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    intro x hx
    simp only [digitOp_apply, mem_iUnion, mem_image, exists_prop] at hx ⊢
    rcases hx with ⟨d, hd, y, hy, rfl⟩
    exact ⟨d, h12 hd, y, ih hy, rfl⟩

/-! ### Subsection 2.1: Projections and $\bm{\alpha}$-Sections -/

theorem isDigitSet_faceCompProjInt {k n : ℕ} (hn : 1 ≤ n) (α : FaceCode k)
    {D : Finset (Fin k → ℤ)} (hD : IsDigitSet n D) :
    IsDigitSet n (D.image (faceCompProjInt α)) := by
  rw [isDigitSet_iff]
  intro d' hd' i
  rcases Finset.mem_image.mp hd' with ⟨d, hd, rfl⟩
  rw [faceCompProjInt_eq]
  by_cases hi : α.val i = 0
  · simp [hi]
    omega
  · simpa [hi] using isDigitSet_iff.mp hD d hd i

lemma faceCompProj_digitSim {k n : ℕ} (α : FaceCode k) (d : Fin k → ℤ)
    (x : EuclideanSpace ℝ (Fin k)) :
    faceCompProj α (digitSim n d x) =
      digitSim n (faceCompProjInt α d) (faceCompProj α x) := by
  ext i
  rw [faceCompProj_apply, digitSim_apply, digitSim_apply, PiLp.smul_apply, PiLp.add_apply,
    PiLp.smul_apply, PiLp.add_apply, toEuc_apply, toEuc_apply, faceCompProjInt_eq]
  by_cases hi : α.val i = 0 <;> simp [hi]

/-- Lemma 1 (`lem1`): For any $\bm{\alpha} \in A_k$, $\mathrm{pr}'_{\bm{\alpha}}(K_D)$ is a
fractal cube with digit set $\mathrm{pr}'_{\bm{\alpha}}(D)$. -/
theorem faceCompProj_fractalCube {k n : ℕ} (hn : 2 ≤ n) (α : FaceCode k)
    (D : Finset (Fin k → ℤ)) :
    faceCompProj α '' fractalCube n D = fractalCube n (D.image (faceCompProjInt α)) := by
  by_cases hD : D.Nonempty
  · have hcomp : IsCompact (faceCompProj α '' fractalCube n D) :=
      (isCompact_fractalCube D).image (faceCompProj α).continuous
    have hne : (D.image (faceCompProjInt α)).Nonempty →
        (faceCompProj α '' fractalCube n D).Nonempty := by
      intro _
      exact ((fractalCube_nonempty_iff hn).mpr hD).image _
    refine eq_fractalCube_of_isCompact_fixed hn hcomp hne ?_
    conv_lhs => rw [fractalCube_eq_biUnion hn D]
    ext y
    simp only [mem_image, mem_iUnion, Finset.mem_image, exists_prop]
    constructor
    · rintro ⟨x, ⟨d, hd, z, hz, rfl⟩, rfl⟩
      exact ⟨faceCompProjInt α d, ⟨d, hd, rfl⟩, faceCompProj α z, ⟨z, hz, rfl⟩,
        (faceCompProj_digitSim α d z).symm⟩
    · rintro ⟨_, ⟨d, hd, rfl⟩, _, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨digitSim n d z, ⟨d, hd, z, hz, rfl⟩, faceCompProj_digitSim α d z⟩
  · have hDe : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hD
    subst hDe
    simp [fractalCube_empty]

lemma digitSim_fixedPoint {k n : ℕ} (hn : 2 ≤ n) (d : Fin k → ℤ) :
    digitSim n d (((n : ℝ) - 1)⁻¹ • toEuc d) = ((n : ℝ) - 1)⁻¹ • toEuc d := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  ext i
  simp only [digitSim_apply, PiLp.smul_apply, PiLp.add_apply, toEuc_apply, smul_eq_mul]
  field_simp
  ring

lemma fixedPoint_mem_unitCube {k n : ℕ} (hn : 2 ≤ n) {d : Fin k → ℤ}
    (hd : ∀ i : Fin k, 0 ≤ d i ∧ d i < (n : ℤ)) :
    ((n : ℝ) - 1)⁻¹ • toEuc d ∈ unitCube k := by
  rw [mem_unitCube_iff]
  intro i
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hd0 : (0 : ℝ) ≤ (d i : ℝ) := by exact_mod_cast (hd i).1
  have hd1 : (d i : ℝ) ≤ (n : ℝ) - 1 := by
    have : d i ≤ (n : ℤ) - 1 := Int.le_sub_one_of_lt (hd i).2
    exact_mod_cast this
  simp only [PiLp.smul_apply, toEuc_apply, smul_eq_mul, mem_Icc]
  exact ⟨mul_nonneg (inv_nonneg.mpr hn1.le) hd0,
    (inv_mul_le_iff₀ hn1).mpr (by simpa using hd1)⟩

private lemma fixedPoint_mem_digitSim_unitCube_iff {k n : ℕ} (hn : 2 ≤ n) {d d₀ : Fin k → ℤ}
    (hd : ∀ i : Fin k, 0 ≤ d i ∧ d i < (n : ℤ))
    (hd₀ : ∀ i : Fin k, 0 ≤ d₀ i ∧ d₀ i < (n : ℤ)) :
    ((n : ℝ) - 1)⁻¹ • toEuc d₀ ∈ digitSim n d '' unitCube k ↔ d = d₀ := by
  constructor
  · rintro ⟨y, hyP, hy_eq⟩
    ext i
    have hyi := mem_unitCube_iff.mp hyP i
    have hcoord := congr_arg (fun x : EuclideanSpace ℝ (Fin k) ↦ x i) hy_eq
    simp only [digitSim_apply, PiLp.smul_apply, PiLp.add_apply, toEuc_apply, smul_eq_mul] at hcoord
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      linarith
    have hy_val : y i = (d₀ i : ℝ) / ((n : ℝ) - 1) + ((d₀ i : ℝ) - (d i : ℝ)) := by
      have hmul := congr_arg ((n : ℝ) * ·) hcoord
      rw [mul_inv_cancel_left₀ hn0] at hmul
      field_simp at hmul ⊢
      linarith
    have hfrac_nonneg : 0 ≤ (d₀ i : ℝ) / ((n : ℝ) - 1) :=
      div_nonneg (by exact_mod_cast (hd₀ i).1) hn1.le
    have hfrac_le_one : (d₀ i : ℝ) / ((n : ℝ) - 1) ≤ 1 := by
      rw [div_le_one hn1]
      exact_mod_cast Int.le_sub_one_of_lt (hd₀ i).2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : d i ≤ d₀ i - 1 := Int.le_sub_one_of_lt hlt
      have hleR : (1 : ℝ) ≤ (d₀ i : ℝ) - (d i : ℝ) := by
        have : (1 : ℤ) ≤ d₀ i - d i := by omega
        exact_mod_cast this
      have hgt1 : 1 < y i := by
        rcases eq_or_lt_of_le (hd₀ i).1 with h0 | hpos
        · have : d i < 0 := by omega
          exact absurd (hd i).1 (not_le.mpr this)
        · have hfrac_pos : 0 < (d₀ i : ℝ) / ((n : ℝ) - 1) :=
            div_pos (by exact_mod_cast hpos) hn1
          linarith
      linarith [hyi.2]
    · have hle : d₀ i + 1 ≤ d i := Int.add_one_le_of_lt hgt
      have hleR : (d₀ i : ℝ) - (d i : ℝ) ≤ -1 := by
        have : d₀ i - d i ≤ -1 := by omega
        exact_mod_cast this
      have hlt0 : y i < 0 := by
        rcases eq_or_lt_of_le (Int.le_sub_one_of_lt (hd₀ i).2) with hmax | hlt_top
        · have : (n : ℤ) ≤ d i := by omega
          exact absurd (hd i).2 (not_lt.mpr this)
        · have hfrac_lt : (d₀ i : ℝ) / ((n : ℝ) - 1) < 1 := by
            rw [div_lt_one hn1]
            exact_mod_cast hlt_top
          linarith
      linarith [hyi.1]
  · rintro rfl
    exact ⟨((n : ℝ) - 1)⁻¹ • toEuc d, fixedPoint_mem_unitCube hn hd, digitSim_fixedPoint hn d⟩

/-- Proposition 2 (`c0inK`), Part 1: For $d_{i_1}, \dots, d_{i_p}, d_0 \in \{0, \dots, n-1\}^k$,
$c_0 = d_0 / (n-1) \in S_{i_1 \dots i_p}(P^k)$ if and only if $d_{i_j} = d_0$ for all $j$. -/
theorem fixedPoint_mem_digitWordMap_unitCube_iff {k n : ℕ} (hn : 2 ≤ n)
    {w : List (Fin k → ℤ)} {d₀ : Fin k → ℤ}
    (hw : ∀ d ∈ w, ∀ i : Fin k, 0 ≤ d i ∧ d i < (n : ℤ))
    (hd₀ : ∀ i : Fin k, 0 ≤ d₀ i ∧ d₀ i < (n : ℤ)) :
    ((n : ℝ) - 1)⁻¹ • toEuc d₀ ∈ digitWordMap n w '' unitCube k ↔ ∀ d ∈ w, d = d₀ := by
  induction w with
  | nil =>
    simp [fixedPoint_mem_unitCube hn hd₀]
  | cons d u ih =>
    have hd : ∀ i : Fin k, 0 ≤ d i ∧ d i < (n : ℤ) := hw d List.mem_cons_self
    have hu : ∀ d' ∈ u, ∀ i : Fin k, 0 ≤ d' i ∧ d' i < (n : ℤ) :=
      fun d' hd' ↦ hw d' (List.mem_cons_of_mem d hd')
    have hmaps_list : ∀ (v : List (Fin k → ℤ)),
        (∀ d' ∈ v, ∀ i : Fin k, 0 ≤ d' i ∧ d' i < (n : ℤ)) →
        digitWordMap n v '' unitCube k ⊆ unitCube k := by
      intro v hv
      induction v with
      | nil => simp
      | cons a v ihv =>
        intro x hx
        rcases hx with ⟨y, hyP, rfl⟩
        rw [digitWordMap_cons, Function.comp_apply]
        have ha : ∀ i : Fin k, 0 ≤ a i ∧ a i < (n : ℤ) := hv a List.mem_cons_self
        have hv' : ∀ d' ∈ v, ∀ i : Fin k, 0 ≤ d' i ∧ d' i < (n : ℤ) :=
          fun d' hd' ↦ hv d' (List.mem_cons_of_mem a hd')
        exact digitSim_mapsTo_unitCube hn ha (ihv hv' ⟨y, hyP, rfl⟩)
    have hu_sub : digitWordMap n u '' unitCube k ⊆ unitCube k := hmaps_list u hu
    rw [digitWordMap_cons, image_comp]
    constructor
    · intro hmem
      have hstep : ((n : ℝ) - 1)⁻¹ • toEuc d₀ ∈ digitSim n d '' unitCube k :=
        image_mono hu_sub hmem
      have hdeq : d = d₀ := (fixedPoint_mem_digitSim_unitCube_iff hn hd hd₀).mp hstep
      subst hdeq
      rcases hmem with ⟨y, hyu, hy_eq⟩
      have hfix := digitSim_fixedPoint hn d
      have hyc : y = ((n : ℝ) - 1)⁻¹ • toEuc d :=
        (bijective_digitSim hn d).1 (hy_eq.trans hfix.symm)
      rw [hyc] at hyu
      intro d' hd'
      rcases List.mem_cons.mp hd' with rfl | hmemu
      · rfl
      · exact (ih hu).mp hyu d' hmemu
    · intro hall
      have hdeq : d = d₀ := hall d List.mem_cons_self
      subst hdeq
      have hmemu : ((n : ℝ) - 1)⁻¹ • toEuc d ∈ digitWordMap n u '' unitCube k :=
        (ih hu).mpr fun d' hd' ↦ hall d' (List.mem_cons_of_mem d hd')
      exact ⟨((n : ℝ) - 1)⁻¹ • toEuc d, hmemu, digitSim_fixedPoint hn d⟩

/-- Proposition 2 (`c0inK`), Part 2: $c_0 = d_0 / (n-1) \in K_D$ if and only if $d_0 \in D$. -/
theorem fixedPoint_mem_fractalCube_iff {k n : ℕ} (hn : 2 ≤ n) {D : Finset (Fin k → ℤ)}
    (hD : IsDigitSet n D) {d₀ : Fin k → ℤ}
    (hd₀ : ∀ i : Fin k, 0 ≤ d₀ i ∧ d₀ i < (n : ℤ)) :
    ((n : ℝ) - 1)⁻¹ • toEuc d₀ ∈ fractalCube n D ↔ d₀ ∈ D := by
  rw [fractalCube_eq_iInter_digitOp hn hD]
  constructor
  · intro hx
    have hx1 := mem_iInter.mp hx 1
    rw [digitOp_iterate_eq_biUnion_wordMap] at hx1
    obtain ⟨w, ⟨hwlen, hwD⟩, y, hyP, hy_eq⟩ := mem_iUnion₂.mp hx1
    cases w with
    | nil => simp at hwlen
    | cons d u =>
      have hu_len : u.length = 0 := Nat.succ.inj hwlen
      rw [List.length_eq_zero_iff] at hu_len
      subst hu_len
      have hd_mem : d ∈ D := hwD d List.mem_cons_self
      have hd_eq : d = d₀ :=
        (fixedPoint_mem_digitSim_unitCube_iff hn (isDigitSet_iff.mp hD d hd_mem) hd₀).mp
          ⟨y, hyP, by simpa using hy_eq⟩
      exact hd_eq ▸ hd_mem
  · intro hd₀_mem
    refine mem_iInter.mpr fun p ↦ ?_
    rw [digitOp_iterate_eq_biUnion_wordMap]
    refine mem_iUnion₂.mpr ⟨List.replicate p d₀, ⟨List.length_replicate, fun d hd ↦ ?_⟩, ?_⟩
    · rw [List.mem_replicate.mp hd |>.2]
      exact hd₀_mem
    · refine ⟨((n : ℝ) - 1)⁻¹ • toEuc d₀, fixedPoint_mem_unitCube hn hd₀, ?_⟩
      induction p with
      | zero => simp
      | succ p ih =>
        rw [List.replicate_succ, digitWordMap_cons, Function.comp_apply, ih,
          digitSim_fixedPoint hn d₀]

/-- Section digit set $\Delta_0 = (\mathrm{pr}'_{\bm{\alpha}})^{-1}(\delta_0) \cap D$. -/
def sectionDigitSet {k : ℕ} (α : FaceCode k) (D : Finset (Fin k → ℤ))
    (δ₀ : Fin k → ℤ) : Finset (Fin k → ℤ) :=
  by
    classical
    exact D.filter fun d ↦ faceCompProjInt α d = δ₀

@[simp] lemma mem_sectionDigitSet_iff {k : ℕ} {α : FaceCode k} {D : Finset (Fin k → ℤ)}
    {δ₀ d : Fin k → ℤ} :
    d ∈ sectionDigitSet α D δ₀ ↔ d ∈ D ∧ faceCompProjInt α d = δ₀ := by
  classical
  simp [sectionDigitSet]

theorem preimage_faceCompProj_inter_unitCube {k : ℕ} (α : FaceCode k)
    (σ₀ : EuclideanSpace ℝ (Fin k)) (hσ : σ₀ ∈ faceCompCube α) :
    faceCompProj α ⁻¹' {σ₀} ∩ unitCube k = (· + σ₀) '' faceOriginCube α := by
  have hσP := (mem_faceCompCube_iff.mp hσ).1
  have hσE := (mem_faceCompCube_iff.mp hσ).2
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_image, mem_faceOriginCube_iff,
    mem_unitCube_iff]
  constructor
  · rintro ⟨hxproj, hxP⟩
    refine ⟨x - σ₀, ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩, sub_add_cancel x σ₀⟩
    · by_cases h0 : α.val i = 0
      · simp [hσE i h0, (hxP i).1, (hxP i).2]
      · have hcoord := congr_arg (fun y : EuclideanSpace ℝ (Fin k) ↦ y i) hxproj
        simp [faceCompProj_apply, h0] at hcoord
        simp [hcoord]
    · have hcoord := congr_arg (fun y : EuclideanSpace ℝ (Fin k) ↦ y i) hxproj
      simp [faceCompProj_apply, hi] at hcoord
      simp [hcoord]
  · rintro ⟨y, ⟨hyP, hyE⟩, rfl⟩
    refine ⟨?_, fun i ↦ ?_⟩
    · ext i
      by_cases h0 : α.val i = 0
      · simp [h0, hσE i h0]
      · simp [h0, hyE i h0]
    · by_cases h0 : α.val i = 0
      · simp [hσE i h0, (hyP i).1, (hyP i).2]
      · simp [hyE i h0, (mem_unitCube_iff.mp hσP i).1, (mem_unitCube_iff.mp hσP i).2]

/-- Case 1 Counterexample to Proposition 3 (`prop:2`) literal text:
`230823.tex:288` prints `K(σ₀) = (σ₀ + P_α) ∩ K` (using `P_α` instead of `P^0_α`), which can be
empty even when `K_{Δ₀}` is nonempty (`k = 1, n = 2, D = {0, 1}, α = 1, δ₀ = 1`). -/
theorem prop2_literal_counterexample :
    ∃ (k n : ℕ) (_ : 2 ≤ n) (D : Finset (Fin k → ℤ)) (_ : IsDigitSet n D)
      (α : FaceCode k) (δ₀ : Fin k → ℤ),
      δ₀ ∈ D.image (faceCompProjInt α) ∧
        let σ₀ : EuclideanSpace ℝ (Fin k) := ((n : ℝ) - 1)⁻¹ • toEuc δ₀
        ((· + σ₀) '' faceCube α) ∩ fractalCube n D ≠
          fractalCube n (sectionDigitSet α D δ₀) := by
  let α : FaceCode 1 := ⟨fun _ ↦ 1, fun _ ↦ Or.inr (Or.inr rfl)⟩
  let d₀ : Fin 1 → ℤ := fun _ ↦ 0
  let d₁ : Fin 1 → ℤ := fun _ ↦ 1
  let D : Finset (Fin 1 → ℤ) := {d₀, d₁}
  have hn : 2 ≤ 2 := le_rfl
  have hD : IsDigitSet 2 D := by
    rw [isDigitSet_iff]
    intro d hd i
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> simp [d₀, d₁]
  refine ⟨1, 2, hn, D, hD, α, d₁, ?_, ?_⟩
  · refine Finset.mem_image.mpr ⟨d₁, by simp [D], ?_⟩
    ext i
    rw [faceCompProjInt_eq]
    simp [α, d₁]
  · dsimp only
    intro heq
    have hmem : toEuc d₁ ∈ fractalCube 2 (sectionDigitSet α D d₁) := by
      have h1 : d₁ ∈ sectionDigitSet α D d₁ := by
        rw [mem_sectionDigitSet_iff]
        refine ⟨by simp [D], ?_⟩
        ext i
        rw [faceCompProjInt_eq]
        simp [α, d₁]
      have hd1 : ∀ i : Fin 1, 0 ≤ d₁ i ∧ d₁ i < (2 : ℤ) := isDigitSet_iff.mp hD d₁ (by simp [D])
      have hΔ : IsDigitSet 2 (sectionDigitSet α D d₁) :=
        isDigitSet_iff.mpr fun d hd ↦ isDigitSet_iff.mp hD d (Finset.mem_filter.mp hd).1
      have hfix := (fixedPoint_mem_fractalCube_iff hn hΔ hd1).mpr h1
      have hscale : (((2 : ℕ) : ℝ) - 1)⁻¹ • toEuc d₁ = toEuc d₁ := by norm_num
      rwa [hscale] at hfix
    rw [← heq] at hmem
    rcases hmem with ⟨⟨y, hyα, hy_eq⟩, hK⟩
    have hy1 : y 0 = 1 := ((mem_faceCube_iff.mp hyα).2 0).1 rfl
    have hcoord := congr_arg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hy_eq
    simp only [PiLp.add_apply, PiLp.smul_apply, toEuc_apply, smul_eq_mul, d₁, Int.cast_one,
      Nat.cast_ofNat] at hcoord
    rw [hy1] at hcoord
    norm_num at hcoord

/-- Repaired Proposition 3 (`prop:2`): For $\delta_0 \in \mathrm{pr}'_{\bm{\alpha}}(D)$ and
$\sigma_0 = \delta_0 / (n-1)$, the section
$K(\sigma_0) = (\mathrm{pr}'_{\bm{\alpha}})^{-1}(\sigma_0) \cap K =
(\sigma_0 + P^0_{\bm{\alpha}}) \cap K$ equals the fractal cube $K_{\Delta_0}$ with digit set
$\Delta_0 = (\mathrm{pr}'_{\bm{\alpha}})^{-1}(\delta_0) \cap D$. -/
theorem section_eq_fractalCube {k n : ℕ} (hn : 2 ≤ n) {D : Finset (Fin k → ℤ)}
    (hD : IsDigitSet n D) (α : FaceCode k) {δ₀ : Fin k → ℤ}
    (hδ₀ : δ₀ ∈ D.image (faceCompProjInt α)) :
    let σ₀ : EuclideanSpace ℝ (Fin k) := ((n : ℝ) - 1)⁻¹ • toEuc δ₀
    faceCompProj α ⁻¹' {σ₀} ∩ fractalCube n D = fractalCube n (sectionDigitSet α D δ₀) ∧
      ((· + σ₀) '' faceOriginCube α) ∩ fractalCube n D =
        fractalCube n (sectionDigitSet α D δ₀) := by
  intro σ₀
  have hδ₀_digit : ∀ i : Fin k, 0 ≤ δ₀ i ∧ δ₀ i < (n : ℤ) :=
    isDigitSet_iff.mp (isDigitSet_faceCompProjInt (by omega : 1 ≤ n) α hD) δ₀ hδ₀
  have hδ₀_zero : ∀ i : Fin k, α.val i = 0 → δ₀ i = 0 := by
    intro i hi
    rcases Finset.mem_image.mp hδ₀ with ⟨d, _, rfl⟩
    rw [faceCompProjInt_eq]
    simp [hi]
  have hσ_comp : σ₀ ∈ faceCompCube α := by
    refine mem_faceCompCube_iff.mpr ⟨fixedPoint_mem_unitCube hn hδ₀_digit, fun i hi ↦ ?_⟩
    simp [σ₀, hδ₀_zero i hi]
  have hΔ_digit : IsDigitSet n (sectionDigitSet α D δ₀) :=
    isDigitSet_iff.mpr fun d hd ↦ isDigitSet_iff.mp hD d (mem_sectionDigitSet_iff.mp hd).1
  have hmain : faceCompProj α ⁻¹' {σ₀} ∩ fractalCube n D =
      fractalCube n (sectionDigitSet α D δ₀) := by
    refine Subset.antisymm ?_ ?_
    · intro x ⟨hxproj, hxK⟩
      rw [fractalCube_eq_iInter_digitOp hn hΔ_digit]
      refine mem_iInter.mpr fun p ↦ ?_
      rw [fractalCube_eq_iInter_digitOp hn hD] at hxK
      have hxp := mem_iInter.mp hxK p
      rw [digitOp_iterate_eq_biUnion_wordMap] at hxp ⊢
      obtain ⟨w, ⟨hwlen, hwD⟩, y, hyP, rfl⟩ := mem_iUnion₂.mp hxp
      refine mem_iUnion₂.mpr ⟨w, ⟨hwlen, fun d hd ↦ ?_⟩, y, hyP, rfl⟩
      rw [mem_sectionDigitSet_iff]
      refine ⟨hwD d hd, ?_⟩
      have hword : faceCompProj α (digitWordMap n w y) =
          digitWordMap n (w.map (faceCompProjInt α)) (faceCompProj α y) := by
        clear hwlen hwD hd hxproj hxK hxp
        induction w with
        | nil => simp
        | cons a u ih =>
          simp only [List.map_cons, digitWordMap_cons, Function.comp_apply, faceCompProj_digitSim,
            ih]
      have hσ_mem : σ₀ ∈ digitWordMap n (w.map (faceCompProjInt α)) '' unitCube k := by
        refine ⟨faceCompProj α y, mem_unitCube_iff.mpr fun i ↦ ?_, ?_⟩
        · have hyi := mem_unitCube_iff.mp hyP i
          by_cases hi : α.val i = 0
          · simp [hi]
          · simp [hi, hyi.1, hyi.2]
        · rw [← hword]
          exact hxproj
      have hwmap : ∀ d' ∈ w.map (faceCompProjInt α), ∀ i : Fin k, 0 ≤ d' i ∧ d' i < (n : ℤ) := by
        intro d' hd'
        rcases List.mem_map.mp hd' with ⟨a, ha, rfl⟩
        exact isDigitSet_iff.mp (isDigitSet_faceCompProjInt (by omega : 1 ≤ n) α hD) _
          (Finset.mem_image_of_mem _ (hwD a ha))
      exact (fixedPoint_mem_digitWordMap_unitCube_iff hn hwmap hδ₀_digit).mp hσ_mem
        (faceCompProjInt α d) (List.mem_map_of_mem hd)
    · intro x hx
      refine ⟨?_, fractalCube_mono hn (fun d hd ↦ (mem_sectionDigitSet_iff.mp hd).1) hD hx⟩
      have himg : faceCompProj α '' fractalCube n (sectionDigitSet α D δ₀) =
          fractalCube n ((sectionDigitSet α D δ₀).image (faceCompProjInt α)) :=
        faceCompProj_fractalCube hn α _
      have him_eq : (sectionDigitSet α D δ₀).image (faceCompProjInt α) = {δ₀} := by
        ext d'
        simp only [Finset.mem_image, Finset.mem_singleton, mem_sectionDigitSet_iff]
        constructor
        · rintro ⟨d, ⟨_, hd⟩, rfl⟩; exact hd
        · rintro rfl
          rcases Finset.mem_image.mp hδ₀ with ⟨d, hdD, hdd⟩
          exact ⟨d, ⟨hdD, hdd⟩, hdd⟩
      rw [him_eq] at himg
      have hsub_single : fractalCube n ({δ₀} : Finset (Fin k → ℤ)) ⊆ {σ₀} := by
        have hfix1 : digitSim n δ₀ σ₀ = σ₀ := digitSim_fixedPoint hn δ₀
        have hfix : {σ₀} = ⋃ d ∈ ({δ₀} : Finset (Fin k → ℤ)), digitSim n d '' ({σ₀} :
            Set (EuclideanSpace ℝ (Fin k))) := by
          simp only [Finset.mem_singleton, iUnion_iUnion_eq_left, image_singleton, hfix1]
        have heq := eq_fractalCube_of_isCompact_fixed hn
          (K := ({σ₀} : Set (EuclideanSpace ℝ (Fin k))))
          isCompact_singleton (fun _ ↦ ⟨σ₀, rfl⟩) hfix
        rw [← heq]
      have hx_im : faceCompProj α x ∈ ({σ₀} : Set (EuclideanSpace ℝ (Fin k))) := by
        rw [← himg] at hsub_single
        exact hsub_single ⟨x, hx, rfl⟩
      exact hx_im
  refine ⟨hmain, ?_⟩
  rw [← preimage_faceCompProj_inter_unitCube α σ₀ hσ_comp]
  have hsub := fractalCube_subset_unitCube hn hD
  ext x
  simp only [mem_inter_iff]
  constructor
  · rintro ⟨⟨hx1, _⟩, hx2⟩
    rw [← hmain]
    exact ⟨hx1, hx2⟩
  · intro hx
    have hx' : x ∈ faceCompProj α ⁻¹' {σ₀} ∩ fractalCube n D := by
      rwa [hmain]
    exact ⟨⟨hx'.1, hsub hx'.2⟩, hx'.2⟩

end

end Papers.arxiv_2410_03388
