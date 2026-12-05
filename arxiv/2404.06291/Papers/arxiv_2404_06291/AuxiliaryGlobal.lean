module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lanjing Bao, Rachel Kuske, Daniil
   Yurchenko, Igor Belykh, "Computer-Assisted Global Analysis for Vibro-Impact Dynamics: A
   Reduced Smooth Maps Approach", arXiv:2404.06291, https://arxiv.org/abs/2404.06291. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06291.CompositeMap
public import Papers.arxiv_2404_06291.EnvelopeCobweb

/-!
# Multi-Update Auxiliary Composite Map and Second-Iterate Velocity Polynomials

Formalization of the multi-update contracting domain hierarchy (`\eqref{An}`, `\eqref{Bn}`),
the full auxiliary composite map (`\eqref{auxM}`), and the closed-form degree-9 second-iterate
velocity polynomial (`\eqref{seconditerativev}`) from Section 6 and Supplementary Section III of
Lanjing Bao, Rachel Kuske, Daniil Yurchenko, and Igor Belykh, *Computer-assisted global analysis
for vibro-impact dynamics: a reduced smooth maps approach* (`arXiv:2404.06291`).

## Main declarations

- **Envelope monotonicity transfer and multi-update contracting hierarchy**:
  `Papers.arxiv_2404_06291.antitoneOn_auxUpperV_of_antitoneOn`,
  `Papers.arxiv_2404_06291.antitoneOn_auxLowerV_of_antitoneOn`,
  `Papers.arxiv_2404_06291.antitoneOn_auxUpperPhi_of_antitoneOn`,
  `Papers.arxiv_2404_06291.antitoneOn_auxLowerPhi_of_antitoneOn`,
  `Papers.arxiv_2404_06291.auxLimitBox`, `Papers.arxiv_2404_06291.auxUpdateBox`,
  `Papers.arxiv_2404_06291.auxUpdateBox_wf`,
  `Papers.arxiv_2404_06291.wcsStep_trap_auxUpdateBox`,
  `Papers.arxiv_2404_06291.mapsTo_auxUpdateBox`,
  `Papers.arxiv_2404_06291.auxUpdateBox_succ_subset`,
  `Papers.arxiv_2404_06291.auxUpdateBox_subset_init`,
  `Papers.arxiv_2404_06291.antitone_auxUpdateBox_width_v`,
  `Papers.arxiv_2404_06291.antitone_auxUpdateBox_width_phi`,
  `Papers.arxiv_2404_06291.exists_forall_mem_Ioo_prod_auxUpdateBox`.
- **Full auxiliary composite map and conservative sandwich**:
  `Papers.arxiv_2404_06291.auxCompositeMap`,
  `Papers.arxiv_2404_06291.auxCompositeMap_of_mem_resetRegion`,
  `Papers.arxiv_2404_06291.auxCompositeMap_of_mem_box`,
  `Papers.arxiv_2404_06291.auxCompositeMap_of_mem_regionR2`,
  `Papers.arxiv_2404_06291.auxCompositeMap_of_mem_regionR3`,
  `Papers.arxiv_2404_06291.auxCompositeMap_of_mem_regionR4`,
  `Papers.arxiv_2404_06291.auxCompositeMap_of_mem_regionR5`,
  `Papers.arxiv_2404_06291.auxCompositeMap_le_and_le_compositeMap_of_mem_regionR1`,
  `Papers.arxiv_2404_06291.auxCompositeMap_le_and_le_compositeMap`.
- **Closed-form degree-9 second-iterate velocity polynomial and disproofs**:
  `Papers.arxiv_2404_06291.secondIterVelCoeff0`..`Papers.arxiv_2404_06291.secondIterVelCoeff6`,
  `Papers.arxiv_2404_06291.secondIterVelCoeff`,
  `Papers.arxiv_2404_06291.mapF1_comp_eq_sum_secondIterVelCoeff`,
  `Papers.arxiv_2404_06291.altCobweb2nd_auxV_mapF1_eq_sum_secondIterVelCoeff`,
  `Papers.arxiv_2404_06291.auxUpperV_comp_auxLowerV_mapF1_eq_sum_secondIterVelCoeff`,
  `Papers.arxiv_2404_06291.suppPrintedAlpha0`,
  `Papers.arxiv_2404_06291.secondIterVelCoeff_zero_eq_mapF1_comp_zero`,
  `Papers.arxiv_2404_06291.suppPrintedAlpha0_ne_mapF1_comp_zero`,
  `Papers.arxiv_2404_06291.mapF1_comp_swap_ne_of_two_cycle`.

## Source correspondence

- `SIADS_computer_assisted_global_analysis.tex`:
  - Section 6.1 (`\label{S6.1auxiliary}`, `\eqref{auxM}`, `\eqref{An}`, `\eqref{Bn}`):
    `Papers.arxiv_2404_06291.auxLimitBox`, `Papers.arxiv_2404_06291.auxUpdateBox`,
    `Papers.arxiv_2404_06291.auxCompositeMap`, `Papers.arxiv_2404_06291.mapsTo_auxUpdateBox`,
    `Papers.arxiv_2404_06291.exists_forall_mem_Ioo_prod_auxUpdateBox`,
    `Papers.arxiv_2404_06291.auxCompositeMap_le_and_le_compositeMap`.
  - Section 6.2 (`\label{S6.2}`, `\label{cobweb12d35_updates}`, `\label{Auximapsd30_updates}`,
    `\label{Auximapsd26}`): `Papers.arxiv_2404_06291.antitone_auxUpdateBox_width_v`,
    `Papers.arxiv_2404_06291.antitone_auxUpdateBox_width_phi`.
  - Section 6.3 (`\label{S6.3GD}`, `\eqref{seconditerativev}`):
    `Papers.arxiv_2404_06291.secondIterVelCoeff`,
    `Papers.arxiv_2404_06291.mapF1_comp_eq_sum_secondIterVelCoeff`,
    `Papers.arxiv_2404_06291.altCobweb2nd_auxV_mapF1_eq_sum_secondIterVelCoeff` (see
    `README.md#formalization-notes`).
- `Supplements_computer_assisted_global_analysis.tex`:
  - Section III (`\eqref{seconditerativev}`, lines 309–456):
    `Papers.arxiv_2404_06291.secondIterVelCoeff`,
    `Papers.arxiv_2404_06291.mapF1_comp_eq_sum_secondIterVelCoeff`.
-/

@[expose] public section

namespace Papers.arxiv_2404_06291

/-! ### Envelope Monotonicity Transfer and Multi-Update Contracting Hierarchy -/

section EnvelopeTransferAndHierarchy

/-- Slice-wise antitonicity in $v$ transfers to `auxUpperV`. -/
theorem antitoneOn_auxUpperV_of_antitoneOn {f : ℝ → ℝ → ℝ} {φMin φMax : ℝ} {s : Set ℝ}
    (hf : Continuous (Function.uncurry f)) (hφ : φMin ≤ φMax)
    (hanti : ∀ φ ∈ Set.Icc φMin φMax, AntitoneOn (fun v ↦ f v φ) s) :
    AntitoneOn (auxUpperV f φMin φMax) s := fun _ hv₁ v₂ hv₂ hv ↦ by
  obtain ⟨φ, hφm, hφeq⟩ := exists_eq_auxUpperV hf hφ v₂
  exact hφeq ▸ (hanti φ hφm hv₁ hv₂ hv).trans (apply_le_auxUpperV hf hφm)

/-- Slice-wise antitonicity in $v$ transfers to `auxLowerV`. -/
theorem antitoneOn_auxLowerV_of_antitoneOn {f : ℝ → ℝ → ℝ} {φMin φMax : ℝ} {s : Set ℝ}
    (hf : Continuous (Function.uncurry f)) (hφ : φMin ≤ φMax)
    (hanti : ∀ φ ∈ Set.Icc φMin φMax, AntitoneOn (fun v ↦ f v φ) s) :
    AntitoneOn (auxLowerV f φMin φMax) s := fun v₁ hv₁ _ hv₂ hv ↦ by
  obtain ⟨φ, hφm, hφeq⟩ := exists_eq_auxLowerV hf hφ v₁
  exact hφeq ▸ (auxLowerV_le_apply hf hφm).trans (hanti φ hφm hv₁ hv₂ hv)

/-- Slice-wise antitonicity in $\varphi$ transfers to `auxUpperPhi`. -/
theorem antitoneOn_auxUpperPhi_of_antitoneOn {g : ℝ → ℝ → ℝ} {vMin vMax : ℝ} {s : Set ℝ}
    (hg : Continuous (Function.uncurry g)) (hv : vMin ≤ vMax)
    (hanti : ∀ v ∈ Set.Icc vMin vMax, AntitoneOn (fun φ ↦ g v φ) s) :
    AntitoneOn (auxUpperPhi g vMin vMax) s := fun _ hφ₁ φ₂ hφ₂ hφ ↦ by
  obtain ⟨v, hvm, hveq⟩ := exists_eq_auxUpperPhi hg hv φ₂
  exact hveq ▸ (hanti v hvm hφ₁ hφ₂ hφ).trans (apply_le_auxUpperPhi hg hvm)

/-- Slice-wise antitonicity in $\varphi$ transfers to `auxLowerPhi`. -/
theorem antitoneOn_auxLowerPhi_of_antitoneOn {g : ℝ → ℝ → ℝ} {vMin vMax : ℝ} {s : Set ℝ}
    (hg : Continuous (Function.uncurry g)) (hv : vMin ≤ vMax)
    (hanti : ∀ v ∈ Set.Icc vMin vMax, AntitoneOn (fun φ ↦ g v φ) s) :
    AntitoneOn (auxLowerPhi g vMin vMax) s := fun φ₁ hφ₁ _ hφ₂ hφ ↦ by
  obtain ⟨v, hvm, hveq⟩ := exists_eq_auxLowerPhi hg hv φ₁
  exact hveq ▸ (auxLowerPhi_le_apply hg hvm).trans (hanti v hvm hφ₁ hφ₂ hφ)

/-- Single outer-update operator mapping a planar bounding box $B = (I_v, I_\varphi)$ to the
pair of limiting WCS intervals of its auxiliary envelopes on $B$. -/
noncomputable def auxLimitBox (f g : ℝ → ℝ → ℝ) (B : (ℝ × ℝ) × (ℝ × ℝ)) :
    (ℝ × ℝ) × (ℝ × ℝ) :=
  (wcsLimit (auxLowerV f B.2.1 B.2.2) (auxUpperV f B.2.1 B.2.2) B.1,
    wcsLimit (auxLowerPhi g B.1.1 B.1.2) (auxUpperPhi g B.1.1 B.1.2) B.2)

lemma auxLimitBox_def (f g : ℝ → ℝ → ℝ) (B : (ℝ × ℝ) × (ℝ × ℝ)) :
    auxLimitBox f g B =
      (wcsLimit (auxLowerV f B.2.1 B.2.2) (auxUpperV f B.2.1 B.2.2) B.1,
        wcsLimit (auxLowerPhi g B.1.1 B.1.2) (auxUpperPhi g B.1.1 B.1.2) B.2) := rfl

@[simp, grind =]
lemma auxLimitBox_fst (f g : ℝ → ℝ → ℝ) (B : (ℝ × ℝ) × (ℝ × ℝ)) :
    (auxLimitBox f g B).1 =
      wcsLimit (auxLowerV f B.2.1 B.2.2) (auxUpperV f B.2.1 B.2.2) B.1 := rfl

@[simp, grind =]
lemma auxLimitBox_snd (f g : ℝ → ℝ → ℝ) (B : (ℝ × ℝ) × (ℝ × ℝ)) :
    (auxLimitBox f g B).2 =
      wcsLimit (auxLowerPhi g B.1.1 B.1.2) (auxUpperPhi g B.1.1 B.1.2) B.2 := rfl

/-- Iterated outer-update box sequence $B_n = (\mathrm{auxLimitBox}\ f\ g)^n(B_0)$, where $n = 0$
is the initial candidate box and $n + 1$ applies WCS limit contraction to $B_n$. -/
noncomputable def auxUpdateBox (f g : ℝ → ℝ → ℝ) (B₀ : (ℝ × ℝ) × (ℝ × ℝ)) (n : ℕ) :
    (ℝ × ℝ) × (ℝ × ℝ) :=
  (auxLimitBox f g)^[n] B₀

lemma auxUpdateBox_def (f g : ℝ → ℝ → ℝ) (B₀ : (ℝ × ℝ) × (ℝ × ℝ)) (n : ℕ) :
    auxUpdateBox f g B₀ n = (auxLimitBox f g)^[n] B₀ := rfl

@[simp, grind =]
lemma auxUpdateBox_zero (f g : ℝ → ℝ → ℝ) (B₀ : (ℝ × ℝ) × (ℝ × ℝ)) :
    auxUpdateBox f g B₀ 0 = B₀ := rfl

@[simp, grind =]
lemma auxUpdateBox_succ (f g : ℝ → ℝ → ℝ) (B₀ : (ℝ × ℝ) × (ℝ × ℝ)) (n : ℕ) :
    auxUpdateBox f g B₀ (n + 1) = auxLimitBox f g (auxUpdateBox f g B₀ n) :=
  Function.iterate_succ_apply' (auxLimitBox f g) n B₀

private lemma wcsStep_trap_of_mapsTo {f g : ℝ → ℝ → ℝ} {B : (ℝ × ℝ) × (ℝ × ℝ)}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (hv : B.1.1 ≤ B.1.2) (hφ : B.2.1 ≤ B.2.2)
    (hmaps : Set.MapsTo (fun p : ℝ × ℝ ↦ (f p.1 p.2, g p.1 p.2))
      (Set.Icc B.1.1 B.1.2 ×ˢ Set.Icc B.2.1 B.2.2)
      (Set.Icc B.1.1 B.1.2 ×ˢ Set.Icc B.2.1 B.2.2)) :
    (B.1.1 ≤ (wcsStep (auxLowerV f B.2.1 B.2.2) (auxUpperV f B.2.1 B.2.2) B.1).1 ∧
      (wcsStep (auxLowerV f B.2.1 B.2.2) (auxUpperV f B.2.1 B.2.2) B.1).2 ≤ B.1.2) ∧
    (B.2.1 ≤ (wcsStep (auxLowerPhi g B.1.1 B.1.2) (auxUpperPhi g B.1.1 B.1.2) B.2).1 ∧
      (wcsStep (auxLowerPhi g B.1.1 B.1.2) (auxUpperPhi g B.1.1 B.1.2) B.2).2 ≤ B.2.2) := by
  have hneV := Set.nonempty_Icc.mpr hv; have hneP := Set.nonempty_Icc.mpr hφ
  obtain ⟨v₁, hv₁, hv₁eq⟩ := ((isCompact_Icc (a := B.1.1) (b := B.1.2)).image_of_continuousOn
    (continuous_auxLowerV hf hφ).continuousOn).sInf_mem (hneV.image _)
  obtain ⟨φ₁, hφ₁, hφ₁eq⟩ := exists_eq_auxLowerV hf hφ v₁
  obtain ⟨v₂, hv₂, hv₂eq⟩ := ((isCompact_Icc (a := B.1.1) (b := B.1.2)).image_of_continuousOn
    (continuous_auxUpperV hf hφ).continuousOn).sSup_mem (hneV.image _)
  obtain ⟨φ₂, hφ₂, hφ₂eq⟩ := exists_eq_auxUpperV hf hφ v₂
  obtain ⟨φ₃, hφ₃, hφ₃eq⟩ := ((isCompact_Icc (a := B.2.1) (b := B.2.2)).image_of_continuousOn
    (continuous_auxLowerPhi hg hv).continuousOn).sInf_mem (hneP.image _)
  obtain ⟨v₃, hv₃, hv₃eq⟩ := exists_eq_auxLowerPhi hg hv φ₃
  obtain ⟨φ₄, hφ₄, hφ₄eq⟩ := ((isCompact_Icc (a := B.2.1) (b := B.2.2)).image_of_continuousOn
    (continuous_auxUpperPhi hg hv).continuousOn).sSup_mem (hneP.image _)
  obtain ⟨v₄, hv₄, hv₄eq⟩ := exists_eq_auxUpperPhi hg hv φ₄
  exact ⟨⟨by rw [wcsStep_fst, ← hv₁eq, ← hφ₁eq]; exact (hmaps (Set.mk_mem_prod hv₁ hφ₁)).1.1,
      by rw [wcsStep_snd, ← hv₂eq, ← hφ₂eq]; exact (hmaps (Set.mk_mem_prod hv₂ hφ₂)).1.2⟩,
    ⟨by rw [wcsStep_fst, ← hφ₃eq, ← hv₃eq]; exact (hmaps (Set.mk_mem_prod hv₃ hφ₃)).2.1,
      by rw [wcsStep_snd, ← hφ₄eq, ← hv₄eq]; exact (hmaps (Set.mk_mem_prod hv₄ hφ₄)).2.2⟩⟩

section AuxUpdateBox

variable {f g : ℝ → ℝ → ℝ} {B₀ : (ℝ × ℝ) × (ℝ × ℝ)}
  (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
  (hv : B₀.1.1 ≤ B₀.1.2) (hφ : B₀.2.1 ≤ B₀.2.2)
  (htrapV : B₀.1.1 ≤ (wcsStep (auxLowerV f B₀.2.1 B₀.2.2) (auxUpperV f B₀.2.1 B₀.2.2) B₀.1).1 ∧
    (wcsStep (auxLowerV f B₀.2.1 B₀.2.2) (auxUpperV f B₀.2.1 B₀.2.2) B₀.1).2 ≤ B₀.1.2)
  (htrapPhi :
    B₀.2.1 ≤ (wcsStep (auxLowerPhi g B₀.1.1 B₀.1.2) (auxUpperPhi g B₀.1.1 B₀.1.2) B₀.2).1 ∧
    (wcsStep (auxLowerPhi g B₀.1.1 B₀.1.2) (auxUpperPhi g B₀.1.1 B₀.1.2) B₀.2).2 ≤ B₀.2.2)

include hf hg hv hφ htrapV htrapPhi

private lemma auxUpdateBox_state (n : ℕ) :
    let B := auxUpdateBox f g B₀ n
    (B.1.1 ≤ B.1.2 ∧ B.2.1 ≤ B.2.2) ∧
      (B.1.1 ≤ (wcsStep (auxLowerV f B.2.1 B.2.2) (auxUpperV f B.2.1 B.2.2) B.1).1 ∧
        (wcsStep (auxLowerV f B.2.1 B.2.2) (auxUpperV f B.2.1 B.2.2) B.1).2 ≤ B.1.2) ∧
      (B.2.1 ≤ (wcsStep (auxLowerPhi g B.1.1 B.1.2) (auxUpperPhi g B.1.1 B.1.2) B.2).1 ∧
        (wcsStep (auxLowerPhi g B.1.1 B.1.2) (auxUpperPhi g B.1.1 B.1.2) B.2).2 ≤ B.2.2) := by
  induction n with
  | zero => exact ⟨⟨hv, hφ⟩, htrapV, htrapPhi⟩
  | succ n ih =>
    rcases ih with ⟨⟨hvn, hφn⟩, htvn, htpn⟩
    have hwfV : (auxUpdateBox f g B₀ (n + 1)).1.1 ≤ (auxUpdateBox f g B₀ (n + 1)).1.2 := by
      rw [auxUpdateBox_succ, auxLimitBox_fst]
      exact wcsLimit_fst_le_snd hvn (continuous_auxLowerV hf hφn).continuousOn
        (continuous_auxUpperV hf hφn).continuousOn (fun v _ ↦ auxLowerV_le_auxUpperV hf hφn v)
        htvn
    have hwfP : (auxUpdateBox f g B₀ (n + 1)).2.1 ≤ (auxUpdateBox f g B₀ (n + 1)).2.2 := by
      rw [auxUpdateBox_succ, auxLimitBox_snd]
      exact wcsLimit_fst_le_snd hφn (continuous_auxLowerPhi hg hvn).continuousOn
        (continuous_auxUpperPhi hg hvn).continuousOn
        (fun φ _ ↦ auxLowerPhi_le_auxUpperPhi hg hvn φ) htpn
    have hmaps : Set.MapsTo (fun p : ℝ × ℝ ↦ (f p.1 p.2, g p.1 p.2))
        (Set.Icc (auxUpdateBox f g B₀ (n + 1)).1.1 (auxUpdateBox f g B₀ (n + 1)).1.2 ×ˢ
          Set.Icc (auxUpdateBox f g B₀ (n + 1)).2.1 (auxUpdateBox f g B₀ (n + 1)).2.2)
        (Set.Icc (auxUpdateBox f g B₀ (n + 1)).1.1 (auxUpdateBox f g B₀ (n + 1)).1.2 ×ˢ
          Set.Icc (auxUpdateBox f g B₀ (n + 1)).2.1 (auxUpdateBox f g B₀ (n + 1)).2.2) := by
      rw [auxUpdateBox_succ, auxLimitBox_fst, auxLimitBox_snd]
      exact mapsTo_Icc_prod_wcsLimit hf hg hvn hφn (by simpa only [Prod.mk.eta] using htvn)
        (by simpa only [Prod.mk.eta] using htpn)
    exact ⟨⟨hwfV, hwfP⟩, wcsStep_trap_of_mapsTo hf hg hwfV hwfP hmaps⟩

/-- Every multi-update box $B_n$ has nonempty velocity and phase intervals. -/
theorem auxUpdateBox_wf (n : ℕ) :
    (auxUpdateBox f g B₀ n).1.1 ≤ (auxUpdateBox f g B₀ n).1.2 ∧
      (auxUpdateBox f g B₀ n).2.1 ≤ (auxUpdateBox f g B₀ n).2.2 :=
  (auxUpdateBox_state hf hg hv hφ htrapV htrapPhi n).1

/-- Preservation of one-step WCS inward trapping across every update index $n \in \mathbb{N}$. -/
theorem wcsStep_trap_auxUpdateBox (n : ℕ) :
    let B := auxUpdateBox f g B₀ n
    (B.1.1 ≤ (wcsStep (auxLowerV f B.2.1 B.2.2) (auxUpperV f B.2.1 B.2.2) B.1).1 ∧
      (wcsStep (auxLowerV f B.2.1 B.2.2) (auxUpperV f B.2.1 B.2.2) B.1).2 ≤ B.1.2) ∧
    (B.2.1 ≤ (wcsStep (auxLowerPhi g B.1.1 B.1.2) (auxUpperPhi g B.1.1 B.1.2) B.2).1 ∧
      (wcsStep (auxLowerPhi g B.1.1 B.1.2) (auxUpperPhi g B.1.1 B.1.2) B.2).2 ≤ B.2.2) :=
  (auxUpdateBox_state hf hg hv hφ htrapV htrapPhi n).2

/-- Forward invariance of every $n$-th updated rectangle under $(f, g)$. -/
theorem mapsTo_auxUpdateBox (n : ℕ) :
    let B := auxUpdateBox f g B₀ n
    Set.MapsTo (fun p : ℝ × ℝ ↦ (f p.1 p.2, g p.1 p.2))
      (Set.Icc B.1.1 B.1.2 ×ˢ Set.Icc B.2.1 B.2.2)
      (Set.Icc B.1.1 B.1.2 ×ˢ Set.Icc B.2.1 B.2.2) := by
  intro B p hp
  rcases auxUpdateBox_state hf hg hv hφ htrapV htrapPhi n with ⟨⟨hvn, hφn⟩, htvn, htpn⟩
  have h1 := mem_Icc_prod_wcsStep_of_one_le hf hg hvn hφn
    (by simpa only [Prod.mk.eta] using htvn) (by simpa only [Prod.mk.eta] using htpn)
    (v₀ := p.1) (φ₀ := p.2) hp le_rfl
  exact ⟨⟨htvn.1.trans h1.1.1, h1.1.2.trans htvn.2⟩, ⟨htpn.1.trans h1.2.1, h1.2.2.trans htpn.2⟩⟩

/-- Nested contraction of consecutive multi-update rectangles: $B_{n+1} \subseteq B_n$. -/
theorem auxUpdateBox_succ_subset (n : ℕ) :
    Set.Icc (auxUpdateBox f g B₀ (n + 1)).1.1 (auxUpdateBox f g B₀ (n + 1)).1.2 ×ˢ
        Set.Icc (auxUpdateBox f g B₀ (n + 1)).2.1 (auxUpdateBox f g B₀ (n + 1)).2.2 ⊆
      Set.Icc (auxUpdateBox f g B₀ n).1.1 (auxUpdateBox f g B₀ n).1.2 ×ˢ
        Set.Icc (auxUpdateBox f g B₀ n).2.1 (auxUpdateBox f g B₀ n).2.2 := by
  rcases auxUpdateBox_state hf hg hv hφ htrapV htrapPhi n with ⟨⟨hvn, hφn⟩, htvn, htpn⟩
  rw [auxUpdateBox_succ, auxLimitBox_fst, auxLimitBox_snd]
  exact Set.prod_mono
    (Icc_wcsLimit_subset_Icc hvn (continuous_auxLowerV hf hφn).continuousOn
      (continuous_auxUpperV hf hφn).continuousOn (fun v _ ↦ auxLowerV_le_auxUpperV hf hφn v) htvn)
    (Icc_wcsLimit_subset_Icc hφn (continuous_auxLowerPhi hg hvn).continuousOn
      (continuous_auxUpperPhi hg hvn).continuousOn
      (fun φ _ ↦ auxLowerPhi_le_auxUpperPhi hg hvn φ) htpn)

/-- Every $n$-th updated rectangle lies inside the initial rectangle $B_0$. -/
theorem auxUpdateBox_subset_init (n : ℕ) :
    Set.Icc (auxUpdateBox f g B₀ n).1.1 (auxUpdateBox f g B₀ n).1.2 ×ˢ
        Set.Icc (auxUpdateBox f g B₀ n).2.1 (auxUpdateBox f g B₀ n).2.2 ⊆
      Set.Icc B₀.1.1 B₀.1.2 ×ˢ Set.Icc B₀.2.1 B₀.2.2 := by
  induction n with
  | zero => exact Set.Subset.rfl
  | succ n ih => exact (auxUpdateBox_succ_subset hf hg hv hφ htrapV htrapPhi n).trans ih

/-- Monotone decrease of velocity-interval width across multi-update steps $n \in \mathbb{N}$. -/
theorem antitone_auxUpdateBox_width_v :
    Antitone (fun n ↦ (auxUpdateBox f g B₀ n).1.2 - (auxUpdateBox f g B₀ n).1.1) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rcases auxUpdateBox_state hf hg hv hφ htrapV htrapPhi n with ⟨⟨hvn, hφn⟩, htvn, _⟩
  have hb := le_wcsLimit_fst_and_wcsLimit_snd_le hvn (continuous_auxLowerV hf hφn).continuousOn
    (continuous_auxUpperV hf hφn).continuousOn (fun v _ ↦ auxLowerV_le_auxUpperV hf hφn v) htvn 0
  rw [auxUpdateBox_succ, auxLimitBox_fst]; simp only [wcsIter_zero] at hb; linarith [hb.1, hb.2]

/-- Monotone decrease of phase-interval width across multi-update steps $n \in \mathbb{N}$. -/
theorem antitone_auxUpdateBox_width_phi :
    Antitone (fun n ↦ (auxUpdateBox f g B₀ n).2.2 - (auxUpdateBox f g B₀ n).2.1) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rcases auxUpdateBox_state hf hg hv hφ htrapV htrapPhi n with ⟨⟨hvn, hφn⟩, _, htpn⟩
  have hb := le_wcsLimit_fst_and_wcsLimit_snd_le hφn (continuous_auxLowerPhi hg hvn).continuousOn
    (continuous_auxUpperPhi hg hvn).continuousOn (fun φ _ ↦ auxLowerPhi_le_auxUpperPhi hg hvn φ)
    htpn 0
  rw [auxUpdateBox_succ, auxLimitBox_snd]; simp only [wcsIter_zero] at hb; linarith [hb.1, hb.2]

omit hf hg hv hφ htrapV htrapPhi in
private lemma clamp_mem_Icc_and_dist_lt {a b t δ : ℝ} (hab : a ≤ b)
    (ht : t ∈ Set.Ioo (a - δ) (b + δ)) (hδ : 0 < δ) :
    max a (min b t) ∈ Set.Icc a b ∧ dist t (max a (min b t)) < δ := by
  refine ⟨⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩, ?_⟩
  rw [Real.dist_eq, abs_lt]
  rcases le_total b t with hbt | htb
  · rw [min_eq_left hbt, max_eq_right hab]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · rw [min_eq_right htb]
    rcases le_total a t with hat | hta
    · rw [max_eq_right hat]; exact ⟨by linarith, by linarith⟩
    · rw [max_eq_left hta]; exact ⟨by linarith [ht.1], by linarith⟩

/-- Uniform global asymptotic attraction of $B_0$ into any open $\varepsilon$-fattening of $B_n$. -/
theorem exists_forall_mem_Ioo_prod_auxUpdateBox {ε : ℝ} (n : ℕ) (hε : 0 < ε) :
    let B := auxUpdateBox f g B₀ n
    ∃ K : ℕ, ∀ k ≥ K, ∀ p₀ ∈ Set.Icc B₀.1.1 B₀.1.2 ×ˢ Set.Icc B₀.2.1 B₀.2.2,
      ((fun p : ℝ × ℝ ↦ (f p.1 p.2, g p.1 p.2))^[k] p₀) ∈
        Set.Ioo (B.1.1 - ε) (B.1.2 + ε) ×ˢ Set.Ioo (B.2.1 - ε) (B.2.2 + ε) := by
  set F : ℝ × ℝ → ℝ × ℝ := fun p ↦ (f p.1 p.2, g p.1 p.2)
  have hFcont : Continuous F :=
    (hf.comp (continuous_fst.prodMk continuous_snd)).prodMk
      (hg.comp (continuous_fst.prodMk continuous_snd))
  have hmaps₀ : ∀ m : ℕ, Set.MapsTo (F^[m])
      (Set.Icc B₀.1.1 B₀.1.2 ×ˢ Set.Icc B₀.2.1 B₀.2.2)
      (Set.Icc B₀.1.1 B₀.1.2 ×ˢ Set.Icc B₀.2.1 B₀.2.2) := fun m ↦
    (mapsTo_auxUpdateBox hf hg hv hφ htrapV htrapPhi 0).iterate m
  induction n generalizing ε with
  | zero =>
    refine ⟨0, fun k _ p₀ hp₀ ↦ ?_⟩
    rcases hmaps₀ k hp₀ with ⟨⟨hv1, hv2⟩, ⟨hp1, hp2⟩⟩
    rw [auxUpdateBox_zero]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  | succ n ih =>
    rcases auxUpdateBox_state hf hg hv hφ htrapV htrapPhi n with ⟨⟨hvn, hφn⟩, htvn, htpn⟩
    obtain ⟨M, hM⟩ := exists_forall_mem_Ioo_prod_wcsLimit hf hg hvn hφn
      (by simpa only [Prod.mk.eta] using htvn) (by simpa only [Prod.mk.eta] using htpn)
      (half_pos hε)
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
      (((isCompact_Icc (a := B₀.1.1) (b := B₀.1.2)).prod
        (isCompact_Icc (a := B₀.2.1) (b := B₀.2.2))).uniformContinuousOn_of_continuous
        (hFcont.iterate M).continuousOn) (ε / 2) (half_pos hε)
    obtain ⟨K₁, hK₁⟩ := ih hδ
    refine ⟨K₁ + M, fun k hk p₀ hp₀ ↦ ?_⟩
    have hjk : M + (k - M) = k := Nat.add_sub_of_le (by omega)
    set x := F^[k - M] p₀
    have hxδ := hK₁ (k - M) (by omega) p₀ hp₀
    set q : ℝ × ℝ := (max (auxUpdateBox f g B₀ n).1.1 (min (auxUpdateBox f g B₀ n).1.2 x.1),
      max (auxUpdateBox f g B₀ n).2.1 (min (auxUpdateBox f g B₀ n).2.2 x.2))
    obtain ⟨hq1, hd1⟩ := clamp_mem_Icc_and_dist_lt hvn hxδ.1 hδ
    obtain ⟨hq2, hd2⟩ := clamp_mem_Icc_and_dist_lt hφn hxδ.2 hδ
    have hq_n : q ∈ Set.Icc (auxUpdateBox f g B₀ n).1.1 (auxUpdateBox f g B₀ n).1.2 ×ˢ
        Set.Icc (auxUpdateBox f g B₀ n).2.1 (auxUpdateBox f g B₀ n).2.2 := ⟨hq1, hq2⟩
    have hdist_F : dist (F^[M] x) (F^[M] q) < ε / 2 :=
      huc x (hmaps₀ (k - M) hp₀) q (auxUpdateBox_subset_init hf hg hv hφ htrapV htrapPhi n hq_n)
        (by rw [Prod.dist_eq]; exact max_lt hd1 hd2)
    have hMq := hM M le_rfl q hq_n
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hdist_F
    have hiter : F^[k] p₀ = F^[M] x := by rw [← hjk, Function.iterate_add_apply]
    rw [hiter, auxUpdateBox_succ, auxLimitBox_fst, auxLimitBox_snd]
    simp only [Prod.mk.eta] at hMq
    exact ⟨⟨by linarith [(abs_lt.mp hdist_F.1).1, hMq.1.1],
        by linarith [(abs_lt.mp hdist_F.1).2, hMq.1.2]⟩,
      ⟨by linarith [(abs_lt.mp hdist_F.2).1, hMq.2.1],
        by linarith [(abs_lt.mp hdist_F.2).2, hMq.2.2]⟩⟩

end AuxUpdateBox

end EnvelopeTransferAndHierarchy

/-! ### Full Auxiliary Composite Return Map and Conservative Sandwich Bounds -/

section AuxCompositeMap

/-- Full piecewise auxiliary composite map replacing the coupled return maps on $B_1$ and
$\mathcal{R}_3$ by decoupled univariate maps $(\xi_1, \eta_1)$ and $(\xi_3, \eta_3)$ while
preserving the reset map and the separable polynomial maps on $\mathcal{R}_2$, $\mathcal{R}_4$,
and $\mathcal{R}_5$. -/
noncomputable def auxCompositeMap (d : ℝ) (B₁ : (ℝ × ℝ) × (ℝ × ℝ))
    (ξ₁ η₁ ξ₃ η₃ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if p.2 > Real.pi ∨ p.2 < 0 then (p.1, 6 / 5)
  else if B₁.1.1 ≤ p.1 ∧ p.1 ≤ B₁.1.2 ∧ B₁.2.1 ≤ p.2 ∧ p.2 ≤ B₁.2.2 then (ξ₁ p.1, η₁ p.2)
  else if p.1 > 63 / 100 - 53 / 100 * p.2 ∧ p.1 > 55 / 100 then (mapF2 d p.1, mapG2 d p.2)
  else if p.1 > 63 / 100 - 53 / 100 * p.2 ∧ 11 / 10 < p.2 ∧ p.2 < 5 / 2 ∧ p.1 < 55 / 100 then
    (mapF4 d p.1, mapG4 d p.2)
  else if 5 / 2 < p.2 ∧ p.2 < Real.pi ∧ p.1 < 55 / 100 then (mapF5 d p.1, mapG5 d p.2)
  else if p.1 < 63 / 100 - 53 / 100 * p.2 then (ξ₃ p.1, η₃ p.2)
  else p

lemma auxCompositeMap_def (d : ℝ) (B₁ : (ℝ × ℝ) × (ℝ × ℝ))
    (ξ₁ η₁ ξ₃ η₃ : ℝ → ℝ) (p : ℝ × ℝ) :
    auxCompositeMap d B₁ ξ₁ η₁ ξ₃ η₃ p =
      if p.2 > Real.pi ∨ p.2 < 0 then (p.1, 6 / 5)
      else if B₁.1.1 ≤ p.1 ∧ p.1 ≤ B₁.1.2 ∧ B₁.2.1 ≤ p.2 ∧ p.2 ≤ B₁.2.2 then (ξ₁ p.1, η₁ p.2)
      else if p.1 > 63 / 100 - 53 / 100 * p.2 ∧ p.1 > 55 / 100 then (mapF2 d p.1, mapG2 d p.2)
      else if p.1 > 63 / 100 - 53 / 100 * p.2 ∧ 11 / 10 < p.2 ∧ p.2 < 5 / 2 ∧ p.1 < 55 / 100 then
        (mapF4 d p.1, mapG4 d p.2)
      else if 5 / 2 < p.2 ∧ p.2 < Real.pi ∧ p.1 < 55 / 100 then (mapF5 d p.1, mapG5 d p.2)
      else if p.1 < 63 / 100 - 53 / 100 * p.2 then (ξ₃ p.1, η₃ p.2)
      else p := rfl

/-- Evaluation of `auxCompositeMap` on `resetRegion`. -/
theorem auxCompositeMap_of_mem_resetRegion {d : ℝ} {B₁ : (ℝ × ℝ) × (ℝ × ℝ)}
    {ξ₁ η₁ ξ₃ η₃ : ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ resetRegion) :
    auxCompositeMap d B₁ ξ₁ η₁ ξ₃ η₃ p = (p.1, 6 / 5) := by
  rw [mem_resetRegion_iff] at hp
  simp only [auxCompositeMap_def, hp, ↓reduceIte]

/-- Evaluation of `auxCompositeMap` on the active box $B_1$ outside `resetRegion`. -/
theorem auxCompositeMap_of_mem_box {d : ℝ} {B₁ : (ℝ × ℝ) × (ℝ × ℝ)}
    {ξ₁ η₁ ξ₃ η₃ : ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc B₁.1.1 B₁.1.2 ×ˢ Set.Icc B₁.2.1 B₁.2.2) (hreset : p ∉ resetRegion) :
    auxCompositeMap d B₁ ξ₁ η₁ ξ₃ η₃ p = (ξ₁ p.1, η₁ p.2) := by
  rw [mem_resetRegion_iff] at hreset
  have hb : B₁.1.1 ≤ p.1 ∧ p.1 ≤ B₁.1.2 ∧ B₁.2.1 ≤ p.2 ∧ p.2 ≤ B₁.2.2 :=
    ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩
  rw [auxCompositeMap_def]; split_ifs; tauto

/-- Evaluation of `auxCompositeMap` on `regionR2` outside the active box $B_1$. -/
theorem auxCompositeMap_of_mem_regionR2 {d : ℝ} {B₁ : (ℝ × ℝ) × (ℝ × ℝ)}
    {ξ₁ η₁ ξ₃ η₃ : ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ regionR2)
    (hbox : p ∉ Set.Icc B₁.1.1 B₁.1.2 ×ˢ Set.Icc B₁.2.1 B₁.2.2) :
    auxCompositeMap d B₁ ξ₁ η₁ ξ₃ η₃ p = (mapF2 d p.1, mapG2 d p.2) := by
  have hnot_reset : ¬ (p.2 > Real.pi ∨ p.2 < 0) :=
    Set.disjoint_right.mp disjoint_resetRegion_regionR2 hp
  rw [mem_regionR2_iff] at hp
  have hnot_b : ¬ (B₁.1.1 ≤ p.1 ∧ p.1 ≤ B₁.1.2 ∧ B₁.2.1 ≤ p.2 ∧ p.2 ≤ B₁.2.2) :=
    fun ⟨h1, h2, h3, h4⟩ ↦ hbox ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  rw [auxCompositeMap_def]; split_ifs <;> tauto

/-- Evaluation of `auxCompositeMap` on `regionR4` outside the active box $B_1$. -/
theorem auxCompositeMap_of_mem_regionR4 {d : ℝ} {B₁ : (ℝ × ℝ) × (ℝ × ℝ)}
    {ξ₁ η₁ ξ₃ η₃ : ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ regionR4)
    (hbox : p ∉ Set.Icc B₁.1.1 B₁.1.2 ×ˢ Set.Icc B₁.2.1 B₁.2.2) :
    auxCompositeMap d B₁ ξ₁ η₁ ξ₃ η₃ p = (mapF4 d p.1, mapG4 d p.2) := by
  have hnot_reset : ¬ (p.2 > Real.pi ∨ p.2 < 0) :=
    Set.disjoint_right.mp disjoint_resetRegion_regionR4 hp
  rw [mem_regionR4_iff] at hp
  have hnot_b : ¬ (B₁.1.1 ≤ p.1 ∧ p.1 ≤ B₁.1.2 ∧ B₁.2.1 ≤ p.2 ∧ p.2 ≤ B₁.2.2) :=
    fun ⟨h1, h2, h3, h4⟩ ↦ hbox ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  have hnot_r2 : ¬ (p.1 > 63 / 100 - 53 / 100 * p.2 ∧ p.1 > 55 / 100) :=
    fun ⟨_, hv⟩ ↦ by linarith [hp.2.2.2]
  rw [auxCompositeMap_def]; split_ifs; tauto

/-- Evaluation of `auxCompositeMap` on `regionR5` outside the active box $B_1$. -/
theorem auxCompositeMap_of_mem_regionR5 {d : ℝ} {B₁ : (ℝ × ℝ) × (ℝ × ℝ)}
    {ξ₁ η₁ ξ₃ η₃ : ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ regionR5)
    (hbox : p ∉ Set.Icc B₁.1.1 B₁.1.2 ×ˢ Set.Icc B₁.2.1 B₁.2.2) :
    auxCompositeMap d B₁ ξ₁ η₁ ξ₃ η₃ p = (mapF5 d p.1, mapG5 d p.2) := by
  have hnot_reset : ¬ (p.2 > Real.pi ∨ p.2 < 0) :=
    Set.disjoint_right.mp disjoint_resetRegion_regionR5 hp
  have hnot_r4 : p ∉ regionR4 := Set.disjoint_right.mp disjoint_regionR4_regionR5 hp
  rw [mem_regionR4_iff] at hnot_r4; rw [mem_regionR5_iff] at hp
  have hnot_b : ¬ (B₁.1.1 ≤ p.1 ∧ p.1 ≤ B₁.1.2 ∧ B₁.2.1 ≤ p.2 ∧ p.2 ≤ B₁.2.2) :=
    fun ⟨h1, h2, h3, h4⟩ ↦ hbox ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  have hnot_r2 : ¬ (p.1 > 63 / 100 - 53 / 100 * p.2 ∧ p.1 > 55 / 100) :=
    fun ⟨_, hv⟩ ↦ by linarith [hp.2.2]
  rw [auxCompositeMap_def]; split_ifs; tauto

/-- Evaluation of `auxCompositeMap` on `regionR3` outside the active box $B_1$. -/
theorem auxCompositeMap_of_mem_regionR3 {d : ℝ} {B₁ : (ℝ × ℝ) × (ℝ × ℝ)}
    {ξ₁ η₁ ξ₃ η₃ : ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ regionR3)
    (hbox : p ∉ Set.Icc B₁.1.1 B₁.1.2 ×ˢ Set.Icc B₁.2.1 B₁.2.2) :
    auxCompositeMap d B₁ ξ₁ η₁ ξ₃ η₃ p = (ξ₃ p.1, η₃ p.2) := by
  have hnot_reset : ¬ (p.2 > Real.pi ∨ p.2 < 0) :=
    Set.disjoint_right.mp disjoint_resetRegion_regionR3 hp
  have hnot_r4 : p ∉ regionR4 := Set.disjoint_right.mp disjoint_regionR3_regionR4.symm hp
  have hnot_r5 : p ∉ regionR5 := Set.disjoint_right.mp disjoint_regionR3_regionR5.symm hp
  rw [mem_regionR4_iff] at hnot_r4; rw [mem_regionR5_iff] at hnot_r5; rw [mem_regionR3_iff] at hp
  have hnot_b : ¬ (B₁.1.1 ≤ p.1 ∧ p.1 ≤ B₁.1.2 ∧ B₁.2.1 ≤ p.2 ∧ p.2 ≤ B₁.2.2) :=
    fun ⟨h1, h2, h3, h4⟩ ↦ hbox ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  have hnot_r2 : ¬ (p.1 > 63 / 100 - 53 / 100 * p.2 ∧ p.1 > 55 / 100) :=
    fun ⟨_, _⟩ ↦ by linarith [hp.2.2.2]
  have hb6 : p.1 < 63 / 100 - 53 / 100 * p.2 := hp.2.2.2
  rw [auxCompositeMap_def]; split_ifs; tauto

/-- On `regionR1`, `compositeMap d p` is sandwiched coordinatewise between `auxCompositeMap`
instantiated with `(auxLowerV, auxLowerPhi)` and with `(auxUpperV, auxUpperPhi)`. -/
theorem auxCompositeMap_le_and_le_compositeMap_of_mem_regionR1 (d : ℝ)
    (ξ₃L η₃L ξ₃U η₃U : ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ regionR1) :
    let B₁ : (ℝ × ℝ) × (ℝ × ℝ) := ((63 / 100, 94 / 100), (15 / 100, 45 / 100))
    let ML := auxCompositeMap d B₁ (auxLowerV (mapF1 d) (15 / 100) (45 / 100))
      (auxLowerPhi (mapG1 d) (63 / 100) (94 / 100)) ξ₃L η₃L
    let MU := auxCompositeMap d B₁ (auxUpperV (mapF1 d) (15 / 100) (45 / 100))
      (auxUpperPhi (mapG1 d) (63 / 100) (94 / 100)) ξ₃U η₃U
    (ML p).1 ≤ (compositeMap d p).1 ∧ (compositeMap d p).1 ≤ (MU p).1 ∧
      (ML p).2 ≤ (compositeMap d p).2 ∧ (compositeMap d p).2 ≤ (MU p).2 := by
  intro B₁ ML MU
  have hnot_reset : p ∉ resetRegion := Set.disjoint_right.mp disjoint_resetRegion_regionR1 hp
  have hbox : p ∈ Set.Icc B₁.1.1 B₁.1.2 ×ˢ Set.Icc B₁.2.1 B₁.2.2 := by
    rw [regionR1_eq_prod] at hp; exact hp
  change (auxCompositeMap _ _ _ _ _ _ p).1 ≤ _ ∧ _ ≤ (auxCompositeMap _ _ _ _ _ _ p).1 ∧
    (auxCompositeMap _ _ _ _ _ _ p).2 ≤ _ ∧ _ ≤ (auxCompositeMap _ _ _ _ _ _ p).2
  rw [compositeMap_of_mem_regionR1 hp, auxCompositeMap_of_mem_box hbox hnot_reset,
    auxCompositeMap_of_mem_box hbox hnot_reset]
  have hv := auxLowerV_le_and_le_auxUpperV (continuous_mapF1 d) hbox.2 (v := p.1)
  have hφ := auxLowerPhi_le_and_le_auxUpperPhi (continuous_mapG1 d) hbox.1 (φ := p.2)
  exact ⟨hv.1, hv.2, hφ.1, hφ.2⟩

/-- Global conservative coordinatewise sandwich bound across $v \ge 0$: with
$B_1 = ((63/100, 94/100), (15/100, 45/100))$, `compositeMap d p` lies between the lower and upper
`auxCompositeMap` envelope instantiations on every state-space branch. -/
theorem auxCompositeMap_le_and_le_compositeMap (d : ℝ) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    let B₁ : (ℝ × ℝ) × (ℝ × ℝ) := ((63 / 100, 94 / 100), (15 / 100, 45 / 100))
    let ML := auxCompositeMap d B₁ (auxLowerV (mapF1 d) (15 / 100) (45 / 100))
      (auxLowerPhi (mapG1 d) (63 / 100) (94 / 100))
      (auxLowerV mapF3 0 (63 / 53)) (auxLowerPhi mapG3 0 (63 / 100))
    let MU := auxCompositeMap d B₁ (auxUpperV (mapF1 d) (15 / 100) (45 / 100))
      (auxUpperPhi (mapG1 d) (63 / 100) (94 / 100))
      (auxUpperV mapF3 0 (63 / 53)) (auxUpperPhi mapG3 0 (63 / 100))
    (ML p).1 ≤ (compositeMap d p).1 ∧ (compositeMap d p).1 ≤ (MU p).1 ∧
      (ML p).2 ≤ (compositeMap d p).2 ∧ (compositeMap d p).2 ≤ (MU p).2 := by
  intro B₁ ML MU
  change (auxCompositeMap _ _ _ _ _ _ p).1 ≤ _ ∧ _ ≤ (auxCompositeMap _ _ _ _ _ _ p).1 ∧
    (auxCompositeMap _ _ _ _ _ _ p).2 ≤ _ ∧ _ ≤ (auxCompositeMap _ _ _ _ _ _ p).2
  have hr1 : (B₁.1.1 ≤ p.1 ∧ p.1 ≤ B₁.1.2 ∧ B₁.2.1 ≤ p.2 ∧ p.2 ≤ B₁.2.2) ↔ p ∈ regionR1 :=
    mem_regionR1_iff.symm
  rw [auxCompositeMap_def, auxCompositeMap_def, compositeMap_def]; simp only [hr1]
  split_ifs with hres hb1 hb2 hb4 hb5 hb3
  · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  · rw [mem_regionR1_iff] at hb1
    have hv := auxLowerV_le_and_le_auxUpperV (continuous_mapF1 d) ⟨hb1.2.2.1, hb1.2.2.2⟩ (v := p.1)
    have hφ := auxLowerPhi_le_and_le_auxUpperPhi (continuous_mapG1 d) ⟨hb1.1, hb1.2.1⟩ (φ := p.2)
    exact ⟨hv.1, hv.2, hφ.1, hφ.2⟩
  · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  · push Not at hres
    have hv := auxLowerV_le_and_le_auxUpperV continuous_mapF3 (φMin := 0) (φMax := 63 / 53)
      ⟨hres.2, by linarith⟩ (v := p.1)
    have hφ := auxLowerPhi_le_and_le_auxUpperPhi continuous_mapG3 (vMin := 0) (vMax := 63 / 100)
      ⟨hp, by linarith [hres.2]⟩ (φ := p.2)
    exact ⟨hv.1, hv.2, hφ.1, hφ.2⟩
  · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩

end AuxCompositeMap

/-! ### Closed-Form Degree-9 Second-Iterate Velocity Polynomial and Errata Disproofs -/

section SecondIteratePolynomial

/-- Degree-$0$ coefficient helper for `secondIterVelCoeff`. -/
def secondIterVelCoeff0 (b0 b1 b2 b3 b4 b5 b6 b7 b8 pI pO : ℝ) : ℝ :=
  b0 + b0 * b2 + b0 ^ 2 * b5 + b0 ^ 3 * b8 + b1 * pO + b0 * b4 * pO + b0 ^ 2 * b7 * pO +
    b3 * pO ^ 2 + b0 * b6 * pO ^ 2 + b1 * b2 * pI + 2 * b0 * b1 * b5 * pI +
    3 * b0 ^ 2 * b1 * b8 * pI + b1 * b4 * pO * pI + 2 * b0 * b1 * b7 * pO * pI +
    b1 * b6 * pO ^ 2 * pI + b2 * b3 * pI ^ 2 + b1 ^ 2 * b5 * pI ^ 2 + 2 * b0 * b3 * b5 * pI ^ 2 +
    3 * b0 * b1 ^ 2 * b8 * pI ^ 2 + 3 * b0 ^ 2 * b3 * b8 * pI ^ 2 + b3 * b4 * pO * pI ^ 2 +
    b1 ^ 2 * b7 * pO * pI ^ 2 + 2 * b0 * b3 * b7 * pO * pI ^ 2 + b3 * b6 * pO ^ 2 * pI ^ 2 +
    2 * b1 * b3 * b5 * pI ^ 3 + b1 ^ 3 * b8 * pI ^ 3 + 6 * b0 * b1 * b3 * b8 * pI ^ 3 +
    2 * b1 * b3 * b7 * pO * pI ^ 3 + b3 ^ 2 * b5 * pI ^ 4 + 3 * b1 ^ 2 * b3 * b8 * pI ^ 4 +
    3 * b0 * b3 ^ 2 * b8 * pI ^ 4 + b3 ^ 2 * b7 * pO * pI ^ 4 + 3 * b1 * b3 ^ 2 * b8 * pI ^ 5 +
    b3 ^ 3 * b8 * pI ^ 6

/-- Degree-$1$ coefficient helper for `secondIterVelCoeff`. -/
def secondIterVelCoeff1 (b0 b1 b2 b3 b4 b5 b6 b7 b8 pI pO : ℝ) : ℝ :=
  b2 ^ 2 + 2 * b0 * b2 * b5 + 3 * b0 ^ 2 * b2 * b8 + b2 * b4 * pO + 2 * b0 * b2 * b7 * pO +
    b2 * b6 * pO ^ 2 + b2 * b4 * pI + 2 * b1 * b2 * b5 * pI + 2 * b0 * b4 * b5 * pI +
    6 * b0 * b1 * b2 * b8 * pI + 3 * b0 ^ 2 * b4 * b8 * pI + b4 ^ 2 * pO * pI +
    2 * b1 * b2 * b7 * pO * pI + 2 * b0 * b4 * b7 * pO * pI + b4 * b6 * pO ^ 2 * pI +
    2 * b2 * b3 * b5 * pI ^ 2 + 2 * b1 * b4 * b5 * pI ^ 2 + b2 * b6 * pI ^ 2 +
    2 * b0 * b5 * b6 * pI ^ 2 + 3 * b1 ^ 2 * b2 * b8 * pI ^ 2 + 6 * b0 * b2 * b3 * b8 * pI ^ 2 +
    6 * b0 * b1 * b4 * b8 * pI ^ 2 + 3 * b0 ^ 2 * b6 * b8 * pI ^ 2 + b4 * b6 * pO * pI ^ 2 +
    2 * b2 * b3 * b7 * pO * pI ^ 2 + 2 * b1 * b4 * b7 * pO * pI ^ 2 +
    2 * b0 * b6 * b7 * pO * pI ^ 2 + b6 ^ 2 * pO ^ 2 * pI ^ 2 + 2 * b3 * b4 * b5 * pI ^ 3 +
    2 * b1 * b5 * b6 * pI ^ 3 + 6 * b1 * b2 * b3 * b8 * pI ^ 3 + 3 * b1 ^ 2 * b4 * b8 * pI ^ 3 +
    6 * b0 * b3 * b4 * b8 * pI ^ 3 + 6 * b0 * b1 * b6 * b8 * pI ^ 3 +
    2 * b3 * b4 * b7 * pO * pI ^ 3 + 2 * b1 * b6 * b7 * pO * pI ^ 3 + 2 * b3 * b5 * b6 * pI ^ 4 +
    3 * b2 * b3 ^ 2 * b8 * pI ^ 4 + 6 * b1 * b3 * b4 * b8 * pI ^ 4 + 3 * b1 ^ 2 * b6 * b8 * pI ^ 4 +
    6 * b0 * b3 * b6 * b8 * pI ^ 4 + 2 * b3 * b6 * b7 * pO * pI ^ 4 +
    3 * b3 ^ 2 * b4 * b8 * pI ^ 5 + 6 * b1 * b3 * b6 * b8 * pI ^ 5 + 3 * b3 ^ 2 * b6 * b8 * pI ^ 6

/-- Degree-$2$ coefficient helper for `secondIterVelCoeff`. -/
def secondIterVelCoeff2 (b0 b1 b2 b3 b4 b5 b6 b7 b8 pI pO : ℝ) : ℝ :=
  b2 * b5 + b2 ^ 2 * b5 + 2 * b0 * b5 ^ 2 + 3 * b0 * b2 ^ 2 * b8 + 3 * b0 ^ 2 * b5 * b8 +
    b4 * b5 * pO + b2 ^ 2 * b7 * pO + 2 * b0 * b5 * b7 * pO + b5 * b6 * pO ^ 2 +
    2 * b2 * b4 * b5 * pI + 2 * b1 * b5 ^ 2 * pI + b2 * b7 * pI + 2 * b0 * b5 * b7 * pI +
    3 * b1 * b2 ^ 2 * b8 * pI + 6 * b0 * b2 * b4 * b8 * pI + 6 * b0 * b1 * b5 * b8 * pI +
    3 * b0 ^ 2 * b7 * b8 * pI + b4 * b7 * pO * pI + 2 * b2 * b4 * b7 * pO * pI +
    2 * b1 * b5 * b7 * pO * pI + 2 * b0 * b7 ^ 2 * pO * pI + b6 * b7 * pO ^ 2 * pI +
    b4 ^ 2 * b5 * pI ^ 2 + 2 * b3 * b5 ^ 2 * pI ^ 2 + 2 * b2 * b5 * b6 * pI ^ 2 +
    2 * b1 * b5 * b7 * pI ^ 2 + 3 * b2 ^ 2 * b3 * b8 * pI ^ 2 + 6 * b1 * b2 * b4 * b8 * pI ^ 2 +
    3 * b0 * b4 ^ 2 * b8 * pI ^ 2 + 3 * b1 ^ 2 * b5 * b8 * pI ^ 2 + 6 * b0 * b3 * b5 * b8 * pI ^ 2 +
    6 * b0 * b2 * b6 * b8 * pI ^ 2 + 6 * b0 * b1 * b7 * b8 * pI ^ 2 + b4 ^ 2 * b7 * pO * pI ^ 2 +
    2 * b3 * b5 * b7 * pO * pI ^ 2 + 2 * b2 * b6 * b7 * pO * pI ^ 2 +
    2 * b1 * b7 ^ 2 * pO * pI ^ 2 + 2 * b4 * b5 * b6 * pI ^ 3 + 2 * b3 * b5 * b7 * pI ^ 3 +
    6 * b2 * b3 * b4 * b8 * pI ^ 3 + 3 * b1 * b4 ^ 2 * b8 * pI ^ 3 +
    6 * b1 * b3 * b5 * b8 * pI ^ 3 + 6 * b1 * b2 * b6 * b8 * pI ^ 3 +
    6 * b0 * b4 * b6 * b8 * pI ^ 3 + 3 * b1 ^ 2 * b7 * b8 * pI ^ 3 +
    6 * b0 * b3 * b7 * b8 * pI ^ 3 + 2 * b4 * b6 * b7 * pO * pI ^ 3 +
    2 * b3 * b7 ^ 2 * pO * pI ^ 3 + b5 * b6 ^ 2 * pI ^ 4 + 3 * b3 * b4 ^ 2 * b8 * pI ^ 4 +
    3 * b3 ^ 2 * b5 * b8 * pI ^ 4 + 6 * b2 * b3 * b6 * b8 * pI ^ 4 +
    6 * b1 * b4 * b6 * b8 * pI ^ 4 + 3 * b0 * b6 ^ 2 * b8 * pI ^ 4 +
    6 * b1 * b3 * b7 * b8 * pI ^ 4 + b6 ^ 2 * b7 * pO * pI ^ 4 + 6 * b3 * b4 * b6 * b8 * pI ^ 5 +
    3 * b1 * b6 ^ 2 * b8 * pI ^ 5 + 3 * b3 ^ 2 * b7 * b8 * pI ^ 5 + 3 * b3 * b6 ^ 2 * b8 * pI ^ 6

/-- Degree-$3$ coefficient helper for `secondIterVelCoeff`. -/
def secondIterVelCoeff3 (b0 b1 b2 b3 b4 b5 b6 b7 b8 pI pO : ℝ) : ℝ :=
  2 * b2 * b5 ^ 2 + b2 * b8 + b2 ^ 3 * b8 + 2 * b0 * b5 * b8 + 6 * b0 * b2 * b5 * b8 +
    3 * b0 ^ 2 * b8 ^ 2 + 2 * b2 * b5 * b7 * pO + b4 * b8 * pO + 2 * b0 * b7 * b8 * pO +
    b6 * b8 * pO ^ 2 + 2 * b4 * b5 ^ 2 * pI + 2 * b2 * b5 * b7 * pI + 3 * b2 ^ 2 * b4 * b8 * pI +
    2 * b1 * b5 * b8 * pI + 6 * b1 * b2 * b5 * b8 * pI + 6 * b0 * b4 * b5 * b8 * pI +
    6 * b0 * b2 * b7 * b8 * pI + 6 * b0 * b1 * b8 ^ 2 * pI + 2 * b4 * b5 * b7 * pO * pI +
    2 * b2 * b7 ^ 2 * pO * pI + 2 * b1 * b7 * b8 * pO * pI + 2 * b5 ^ 2 * b6 * pI ^ 2 +
    2 * b4 * b5 * b7 * pI ^ 2 + 3 * b2 * b4 ^ 2 * b8 * pI ^ 2 + 2 * b3 * b5 * b8 * pI ^ 2 +
    6 * b2 * b3 * b5 * b8 * pI ^ 2 + 6 * b1 * b4 * b5 * b8 * pI ^ 2 +
    3 * b2 ^ 2 * b6 * b8 * pI ^ 2 + 6 * b0 * b5 * b6 * b8 * pI ^ 2 +
    6 * b1 * b2 * b7 * b8 * pI ^ 2 + 6 * b0 * b4 * b7 * b8 * pI ^ 2 + 3 * b1 ^ 2 * b8 ^ 2 * pI ^ 2 +
    6 * b0 * b3 * b8 ^ 2 * pI ^ 2 + 2 * b5 * b6 * b7 * pO * pI ^ 2 + 2 * b4 * b7 ^ 2 * pO * pI ^ 2 +
    2 * b3 * b7 * b8 * pO * pI ^ 2 + 2 * b5 * b6 * b7 * pI ^ 3 + b4 ^ 3 * b8 * pI ^ 3 +
    6 * b3 * b4 * b5 * b8 * pI ^ 3 + 6 * b2 * b4 * b6 * b8 * pI ^ 3 +
    6 * b1 * b5 * b6 * b8 * pI ^ 3 + 6 * b2 * b3 * b7 * b8 * pI ^ 3 +
    6 * b1 * b4 * b7 * b8 * pI ^ 3 + 6 * b0 * b6 * b7 * b8 * pI ^ 3 +
    6 * b1 * b3 * b8 ^ 2 * pI ^ 3 + 2 * b6 * b7 ^ 2 * pO * pI ^ 3 + 3 * b4 ^ 2 * b6 * b8 * pI ^ 4 +
    6 * b3 * b5 * b6 * b8 * pI ^ 4 + 3 * b2 * b6 ^ 2 * b8 * pI ^ 4 +
    6 * b3 * b4 * b7 * b8 * pI ^ 4 + 6 * b1 * b6 * b7 * b8 * pI ^ 4 + 3 * b3 ^ 2 * b8 ^ 2 * pI ^ 4 +
    3 * b4 * b6 ^ 2 * b8 * pI ^ 5 + 6 * b3 * b6 * b7 * b8 * pI ^ 5 + b6 ^ 3 * b8 * pI ^ 6

/-- Degree-$4$ coefficient helper for `secondIterVelCoeff`. -/
def secondIterVelCoeff4 (b0 b1 b2 b3 b4 b5 b6 b7 b8 pI pO : ℝ) : ℝ :=
  b5 ^ 3 + 2 * b2 * b5 * b8 + 3 * b2 ^ 2 * b5 * b8 + 3 * b0 * b5 ^ 2 * b8 + 6 * b0 * b2 * b8 ^ 2 +
    b5 ^ 2 * b7 * pO + 2 * b2 * b7 * b8 * pO + 2 * b5 ^ 2 * b7 * pI + 2 * b4 * b5 * b8 * pI +
    6 * b2 * b4 * b5 * b8 * pI + 3 * b1 * b5 ^ 2 * b8 * pI + 3 * b2 ^ 2 * b7 * b8 * pI +
    6 * b0 * b5 * b7 * b8 * pI + 6 * b1 * b2 * b8 ^ 2 * pI + 6 * b0 * b4 * b8 ^ 2 * pI +
    2 * b5 * b7 ^ 2 * pO * pI + 2 * b4 * b7 * b8 * pO * pI + b5 * b7 ^ 2 * pI ^ 2 +
    3 * b4 ^ 2 * b5 * b8 * pI ^ 2 + 3 * b3 * b5 ^ 2 * b8 * pI ^ 2 + 2 * b5 * b6 * b8 * pI ^ 2 +
    6 * b2 * b5 * b6 * b8 * pI ^ 2 + 6 * b2 * b4 * b7 * b8 * pI ^ 2 +
    6 * b1 * b5 * b7 * b8 * pI ^ 2 + 3 * b0 * b7 ^ 2 * b8 * pI ^ 2 + 6 * b2 * b3 * b8 ^ 2 * pI ^ 2 +
    6 * b1 * b4 * b8 ^ 2 * pI ^ 2 + 6 * b0 * b6 * b8 ^ 2 * pI ^ 2 + b7 ^ 3 * pO * pI ^ 2 +
    2 * b6 * b7 * b8 * pO * pI ^ 2 + 6 * b4 * b5 * b6 * b8 * pI ^ 3 +
    3 * b4 ^ 2 * b7 * b8 * pI ^ 3 + 6 * b3 * b5 * b7 * b8 * pI ^ 3 +
    6 * b2 * b6 * b7 * b8 * pI ^ 3 + 3 * b1 * b7 ^ 2 * b8 * pI ^ 3 + 6 * b3 * b4 * b8 ^ 2 * pI ^ 3 +
    6 * b1 * b6 * b8 ^ 2 * pI ^ 3 + 3 * b5 * b6 ^ 2 * b8 * pI ^ 4 + 6 * b4 * b6 * b7 * b8 * pI ^ 4 +
    3 * b3 * b7 ^ 2 * b8 * pI ^ 4 + 6 * b3 * b6 * b8 ^ 2 * pI ^ 4 + 3 * b6 ^ 2 * b7 * b8 * pI ^ 5

/-- Degree-$5$ coefficient helper for `secondIterVelCoeff`. -/
def secondIterVelCoeff5 (b0 b1 b2 b3 b4 b5 b6 b7 b8 pI pO : ℝ) : ℝ :=
  2 * b5 ^ 2 * b8 + 3 * b2 * b5 ^ 2 * b8 + 3 * b2 ^ 2 * b8 ^ 2 + 6 * b0 * b5 * b8 ^ 2 +
    2 * b5 * b7 * b8 * pO + 3 * b4 * b5 ^ 2 * b8 * pI + 2 * b5 * b7 * b8 * pI +
    6 * b2 * b5 * b7 * b8 * pI + 6 * b2 * b4 * b8 ^ 2 * pI + 6 * b1 * b5 * b8 ^ 2 * pI +
    6 * b0 * b7 * b8 ^ 2 * pI + 2 * b7 ^ 2 * b8 * pO * pI + 3 * b5 ^ 2 * b6 * b8 * pI ^ 2 +
    6 * b4 * b5 * b7 * b8 * pI ^ 2 + 3 * b2 * b7 ^ 2 * b8 * pI ^ 2 + 3 * b4 ^ 2 * b8 ^ 2 * pI ^ 2 +
    6 * b3 * b5 * b8 ^ 2 * pI ^ 2 + 6 * b2 * b6 * b8 ^ 2 * pI ^ 2 + 6 * b1 * b7 * b8 ^ 2 * pI ^ 2 +
    6 * b5 * b6 * b7 * b8 * pI ^ 3 + 3 * b4 * b7 ^ 2 * b8 * pI ^ 3 + 6 * b4 * b6 * b8 ^ 2 * pI ^ 3 +
    6 * b3 * b7 * b8 ^ 2 * pI ^ 3 + 3 * b6 * b7 ^ 2 * b8 * pI ^ 4 + 3 * b6 ^ 2 * b8 ^ 2 * pI ^ 4

/-- Degree-$6$ coefficient helper for `secondIterVelCoeff`. -/
def secondIterVelCoeff6 (b0 b1 b2 b3 b4 b5 b6 b7 b8 pI pO : ℝ) : ℝ :=
  b5 ^ 3 * b8 + b5 * b8 ^ 2 + 6 * b2 * b5 * b8 ^ 2 + 3 * b0 * b8 ^ 3 + b7 * b8 ^ 2 * pO +
    3 * b5 ^ 2 * b7 * b8 * pI + 6 * b4 * b5 * b8 ^ 2 * pI + 6 * b2 * b7 * b8 ^ 2 * pI +
    3 * b1 * b8 ^ 3 * pI + 3 * b5 * b7 ^ 2 * b8 * pI ^ 2 + 6 * b5 * b6 * b8 ^ 2 * pI ^ 2 +
    6 * b4 * b7 * b8 ^ 2 * pI ^ 2 + 3 * b3 * b8 ^ 3 * pI ^ 2 + b7 ^ 3 * b8 * pI ^ 3 +
    6 * b6 * b7 * b8 ^ 2 * pI ^ 3

/-- Exact degree-$9$ polynomial coefficients $\alpha_0, \dots, \alpha_9$ of the composed velocity
return map $v \mapsto f_b(f_b(v, \varphi_{\mathrm{inner}}), \varphi_{\mathrm{outer}})$ for a
cubic-quadratic coefficient vector $b : \mathrm{Fin}\ 9 \to \mathbb{R}$. -/
def secondIterVelCoeff (b : Fin 9 → ℝ) (φIn φOut : ℝ) : Fin 10 → ℝ
  | 0 => secondIterVelCoeff0 (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) φIn φOut
  | 1 => secondIterVelCoeff1 (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) φIn φOut
  | 2 => secondIterVelCoeff2 (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) φIn φOut
  | 3 => secondIterVelCoeff3 (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) φIn φOut
  | 4 => secondIterVelCoeff4 (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) φIn φOut
  | 5 => secondIterVelCoeff5 (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) φIn φOut
  | 6 => secondIterVelCoeff6 (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) φIn φOut
  | 7 => 3 * b 5 ^ 2 * b 8 ^ 2 + 3 * b 2 * b 8 ^ 3 + 6 * b 5 * b 7 * b 8 ^ 2 * φIn +
      3 * b 4 * b 8 ^ 3 * φIn + 3 * b 7 ^ 2 * b 8 ^ 2 * φIn ^ 2 + 3 * b 6 * b 8 ^ 3 * φIn ^ 2
  | 8 => 3 * b 5 * b 8 ^ 3 + 3 * b 7 * b 8 ^ 3 * φIn
  | 9 => b 8 ^ 4

@[simp, grind =]
lemma secondIterVelCoeff_zero (b : Fin 9 → ℝ) (φIn φOut : ℝ) :
    secondIterVelCoeff b φIn φOut 0 =
      secondIterVelCoeff0 (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) φIn φOut := rfl

@[simp, grind =]
lemma secondIterVelCoeff_nine (b : Fin 9 → ℝ) (φIn φOut : ℝ) :
    secondIterVelCoeff b φIn φOut 9 = b 8 ^ 4 := rfl

private lemma sum_fin10_pow (f : Fin 10 → ℝ) (v : ℝ) :
    ∑ i : Fin 10, f i * v ^ (i : ℕ) =
      f 0 + f 1 * v + f 2 * v ^ 2 + f 3 * v ^ 3 + f 4 * v ^ 4 + f 5 * v ^ 5 + f 6 * v ^ 6 +
        f 7 * v ^ 7 + f 8 * v ^ 8 + f 9 * v ^ 9 := by
  simp only [Fin.sum_univ_ofNat, Fin.coe_ofNat_eq_mod]
  norm_num only
  ring

private lemma cubicQuad_comp_eq_sum_secondIterVelCoeff (b : Fin 9 → ℝ) (v φIn φOut : ℝ) :
    let fb := fun u ψ ↦ b 0 + b 1 * ψ + b 2 * u + b 3 * ψ ^ 2 + b 4 * ψ * u + b 5 * u ^ 2 +
      b 6 * ψ ^ 2 * u + b 7 * ψ * u ^ 2 + b 8 * u ^ 3
    fb (fb v φIn) φOut = ∑ i : Fin 10, secondIterVelCoeff b φIn φOut i * v ^ (i : ℕ) := by
  intro fb
  rw [sum_fin10_pow]
  dsimp only [fb, secondIterVelCoeff, secondIterVelCoeff0, secondIterVelCoeff1,
    secondIterVelCoeff2, secondIterVelCoeff3, secondIterVelCoeff4, secondIterVelCoeff5,
    secondIterVelCoeff6]
  ring

/-- Exact closed-form degree-$9$ polynomial expansion of the second-iterate velocity map
$v \mapsto f_1(f_1(v, \varphi_{\mathrm{inner}}), \varphi_{\mathrm{outer}})$. -/
theorem mapF1_comp_eq_sum_secondIterVelCoeff (d v φInner φOuter : ℝ) :
    mapF1 d (mapF1 d v φInner) φOuter =
      ∑ i : Fin 10, secondIterVelCoeff (r1CoeffB d) φInner φOuter i * v ^ (i : ℕ) := by
  rw [mapF1_def, mapF1_def]
  exact cubicQuad_comp_eq_sum_secondIterVelCoeff (r1CoeffB d) v φInner φOuter

/-- Under $\varphi$-antitonicity on $[\varphi_{\min}, \varphi_{\max}]$, the alternating
second-iterate map `altCobweb2nd` evaluates $f_1(f_1(v, \varphi_{\min}), \varphi_{\max})$, matching
`secondIterVelCoeff` at $(\varphi_{\min}, \varphi_{\max})$. -/
theorem altCobweb2nd_auxV_mapF1_eq_sum_secondIterVelCoeff {d φMin φMax v : ℝ}
    (hφ : φMin ≤ φMax)
    (hantiV : AntitoneOn (fun φ ↦ mapF1 d v φ) (Set.Icc φMin φMax))
    (hantiU : AntitoneOn (fun φ ↦ mapF1 d (mapF1 d v φMin) φ) (Set.Icc φMin φMax)) :
    altCobweb2nd (auxLowerV (mapF1 d) φMin φMax) (auxUpperV (mapF1 d) φMin φMax) v =
      ∑ i : Fin 10, secondIterVelCoeff (r1CoeffB d) φMin φMax i * v ^ (i : ℕ) := by
  rw [altCobweb2nd_apply, auxUpperV_eq_of_antitoneOn hantiV hφ,
    auxLowerV_eq_of_antitoneOn hantiU hφ, mapF1_comp_eq_sum_secondIterVelCoeff]

/-- Under $\varphi$-antitonicity on $[\varphi_{\min}, \varphi_{\max}]$, the reversed composition
$\xi_U(\xi_L(v))$ evaluates $f_1(f_1(v, \varphi_{\max}), \varphi_{\min})$, matching
`secondIterVelCoeff` at $(\varphi_{\max}, \varphi_{\min})$. -/
theorem auxUpperV_comp_auxLowerV_mapF1_eq_sum_secondIterVelCoeff {d φMin φMax v : ℝ}
    (hφ : φMin ≤ φMax)
    (hantiV : AntitoneOn (fun φ ↦ mapF1 d v φ) (Set.Icc φMin φMax))
    (hantiL : AntitoneOn (fun φ ↦ mapF1 d (mapF1 d v φMax) φ) (Set.Icc φMin φMax)) :
    auxUpperV (mapF1 d) φMin φMax (auxLowerV (mapF1 d) φMin φMax v) =
      ∑ i : Fin 10, secondIterVelCoeff (r1CoeffB d) φMax φMin i * v ^ (i : ℕ) := by
  rw [auxLowerV_eq_of_antitoneOn hantiV hφ, auxUpperV_eq_of_antitoneOn hantiL hφ,
    mapF1_comp_eq_sum_secondIterVelCoeff]

/-- Constant term $\alpha_0$ as printed with the spurious trailing monomial
$+ 3 b_3^2 b_6 b_8 \varphi_{\max}^6$. -/
def suppPrintedAlpha0 (b : Fin 9 → ℝ) (φMax φMin : ℝ) : ℝ :=
  secondIterVelCoeff b φMax φMin 0 + 3 * b 3 ^ 2 * b 6 * b 8 * φMax ^ 6

lemma suppPrintedAlpha0_def (b : Fin 9 → ℝ) (φMax φMin : ℝ) :
    suppPrintedAlpha0 b φMax φMin =
      secondIterVelCoeff b φMax φMin 0 + 3 * b 3 ^ 2 * b 6 * b 8 * φMax ^ 6 := rfl

/-- The exact constant coefficient `secondIterVelCoeff (r1CoeffB d) φMax φMin 0` equals the
composed velocity map at $v = 0$. -/
theorem secondIterVelCoeff_zero_eq_mapF1_comp_zero (d φMax φMin : ℝ) :
    secondIterVelCoeff (r1CoeffB d) φMax φMin 0 = mapF1 d (mapF1 d 0 φMax) φMin := by
  rw [mapF1_comp_eq_sum_secondIterVelCoeff d 0 φMax φMin, sum_fin10_pow]
  ring

/-- Disproof of the printed constant term `suppPrintedAlpha0`: at $d = 35/100$,
$\varphi_{\max} = 1/2$, $\varphi_{\min} = 1/5$, the trailing monomial $+ 3 b_3^2 b_6 b_8
\varphi_{\max}^6$ is nonzero, so `suppPrintedAlpha0` disagrees with $f_1(f_1(0, 1/2), 1/5)$. -/
theorem suppPrintedAlpha0_ne_mapF1_comp_zero :
    suppPrintedAlpha0 (r1CoeffB (35 / 100)) (1 / 2) (1 / 5) ≠
      mapF1 (35 / 100) (mapF1 (35 / 100) 0 (1 / 2)) (1 / 5) := by
  rw [← secondIterVelCoeff_zero_eq_mapF1_comp_zero, suppPrintedAlpha0_def]
  intro heq
  have hzero : 3 * r1CoeffB (35 / 100) 3 ^ 2 * r1CoeffB (35 / 100) 6 *
      r1CoeffB (35 / 100) 8 * (1 / 2) ^ 6 = 0 := by linarith
  rw [r1CoeffB_three, r1CoeffB_six, r1CoeffB_eight] at hzero
  norm_num at hzero

/-- Phase-endpoint swap refutation on any non-degenerate $2$-cycle $p_v < q_v$ in
$[v_{\min}, v_{\max}]$: when $q_v = f_1(p_v, \varphi_{\min})$, $p_v = f_1(q_v, \varphi_{\max})$,
and $v \mapsto f_1(f_1(v, \varphi_{\max}), \varphi_{\min})$ has a unique fixed point on
$[v_{\min}, v_{\max}]$, that fixed point is $q_v$, so $f_1(f_1(p_v, \varphi_{\min}),
\varphi_{\max}) = p_v$ whereas $f_1(f_1(p_v, \varphi_{\max}), \varphi_{\min}) \ne p_v$. -/
theorem mapF1_comp_swap_ne_of_two_cycle {d vMin vMax φMin φMax pv qv : ℝ}
    (hpv : pv ∈ Set.Icc vMin vMax) (hqv : qv ∈ Set.Icc vMin vMax) (hpq : pv < qv)
    (hq_eq : qv = mapF1 d pv φMin) (hp_eq : pv = mapF1 d qv φMax)
    (huniq : ∃! v, v ∈ Set.Icc vMin vMax ∧ mapF1 d (mapF1 d v φMax) φMin = v) :
    mapF1 d (mapF1 d pv φMin) φMax = pv ∧
      mapF1 d (mapF1 d qv φMax) φMin = qv ∧
      mapF1 d (mapF1 d pv φMax) φMin ≠ pv := by
  have hfp_p : mapF1 d (mapF1 d pv φMin) φMax = pv := by rw [← hq_eq, ← hp_eq]
  have hfp_q : mapF1 d (mapF1 d qv φMax) φMin = qv := by rw [← hp_eq, ← hq_eq]
  refine ⟨hfp_p, hfp_q, fun hbad ↦ hpq.ne ?_⟩
  exact huniq.unique ⟨hpv, hbad⟩ ⟨hqv, hfp_q⟩

end SecondIteratePolynomial

end Papers.arxiv_2404_06291
