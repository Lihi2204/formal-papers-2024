module

/- Source paper attribution (adapted work):
   Adapted from Zheyan Wan (https://arxiv.org/abs/2407.07131); copyright (c) 2024 the author(s),
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv-2407.07131/README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2407_07131.PachnerMatrices
public import Papers.arxiv_2407_07131.Vectors

/-! # Pentagon, Hexagon, and Heptagon Solutions to the Polygon Equation

Explicit low-dimensional solutions to the pentagon ($n = 5$), hexagon ($n = 6$), and heptagon
($n = 7$) equations via rational simplex vectors and Vandermonde-ratio Pachner move matrices,
together with formal disproofs and sharp repairs of the printed matrix and Vandermonde-sign errata:
- Triangle vectors `pentagonTriangleVec`, invertible $2 \times 2$ Pachner $2$-$2$ matrices
  `pachner22Matrix`, pentagon triangulations `pentagonTri1`–`pentagonTri5`, disproof of the
  printed transposed LHS product over `ℚ`, and the repaired pentagon equation over any field;
- Tetrahedron vectors `hexagonTetraVec`, $3 \times 2$ Pachner $2$-$3$ matrices `pachner23Matrix`,
  shifted-octahedron triangulations `hexagonTri1`–`hexagonTri6`, and the $6 \times 3$ hexagon
  equation bridged to `extendedPachnerMatrix` and `extendedMoveSeqMatrix`;
- Rational $4$-simplex weights `heptagonFourSimplexF`, the rank-$3$ $6 \times 6$ matrix
  `heptagonSixMatrix` in characteristic zero, the invertible $3 \times 3$ Pachner $3$-$3$ matrix
  `pachner33Matrix`, the $4 \times 4$ repeated-row Vandermonde identity, and the Vandermonde sign
  erratum disproof and ratio-invariance repair.

## Main declarations
- `Papers.arxiv_2407_07131.pentagonTriangleVec`, `Papers.arxiv_2407_07131.pachner22Matrix`,
  `Papers.arxiv_2407_07131.pentagon_printedLhs_mul_ne_rhs_rat`,
  `Papers.arxiv_2407_07131.pentagon_lhs_mul_eq_rhs`,
  `Papers.arxiv_2407_07131.extendedMoveSeqMatrix_lhsMoves_five`,
  `Papers.arxiv_2407_07131.extendedMoveSeqMatrix_rhsMoves_five`
- `Papers.arxiv_2407_07131.hexagonTetraVec`, `Papers.arxiv_2407_07131.pachner23Matrix`,
  `Papers.arxiv_2407_07131.hexagon_lhs_mul_eq_rhs`,
  `Papers.arxiv_2407_07131.extendedMoveSeqMatrix_lhsMoves_six`,
  `Papers.arxiv_2407_07131.extendedMoveSeqMatrix_rhsMoves_six`
- `Papers.arxiv_2407_07131.heptagonFourSimplexF`, `Papers.arxiv_2407_07131.heptagonSixMatrix`,
  `Papers.arxiv_2407_07131.rank_heptagonSixMatrix`, `Papers.arxiv_2407_07131.pachner33Matrix`,
  `Papers.arxiv_2407_07131.pachner33Matrix_mul_heptagonInMatrix`,
  `Papers.arxiv_2407_07131.vandermondeDet_three_ne_falling_prod_rat`,
  `Papers.arxiv_2407_07131.vandermondeDet_three_eq`,
  `Papers.arxiv_2407_07131.pachner33Matrix_eq_fallingVandermonde_ratio`
## Source correspondence
- `\label{sec:pentagon}`, `\label{sec:Pachner-2-2}`, `\label{eq:P-2-2}`, `\label{eq:pentagon}`
  (`polygon.tex`, lines 881–966).
- `\label{sec:hexagon}`, `\label{sec:Pachner}`, `\label{eq:P}`, `\label{eq:hexagon}`
  (`polygon.tex`, lines 973–1080).
- `\label{sec:heptagon}` (`polygon.tex`, lines 1081–1136). -/
@[expose] public section
namespace Papers.arxiv_2407_07131
/-! ### Shared evaluation helpers -/
private lemma submatrix_mul_equiv {l m k l' m' k' R : Type*} [Fintype m] [Fintype m'] [Semiring R]
    (A : Matrix l m R) (B : Matrix m k R) (el : l' → l) (em : m' ≃ m) (ek : k' → k) :
    (A * B).submatrix el ek = A.submatrix el em * B.submatrix em ek := by
  ext i j; simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp em fun x ↦ A (el i) x * B x (ek j)).symm
private lemma vandermondeDet_pair {n : ℕ} {R : Type*} [CommRing R] (ζ : Fin n → R)
    (a b : Fin n) : vandermondeDet ζ ![a, b] = ζ b - ζ a := by
  rw [vandermondeDet_def, Matrix.det_fin_two]; simp
private lemma ofFinEmbEquiv_symm_coe_eq {n k : ℕ} (s : Set.powersetCard (Fin n) k)
    (f : Fin k → Fin n) (hf : StrictMono f) (hs : Finset.univ.image f = s.val) :
    (Set.powersetCard.ofFinEmbEquiv.symm s : Fin k → Fin n) = f := by
  have heq : s = Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono f hf) := by
    ext x; change x ∈ s.val ↔ x ∈ Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono f hf)
    rw [Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range, ← hs, Finset.mem_image]
    exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, hi⟩⟩
  rw [heq, Equiv.symm_apply_apply]; rfl
private lemma triangulationEnum_val_eq {n m : ℕ} {T : Finset (Simplex n)}
    (v : Fin m → Simplex n) (fv : Fin m → Fin (n - 2) → Fin n)
    (hT : Finset.univ.image v = T) (hcard : m = T.card) (hf_mono : ∀ r, StrictMono (fv r))
    (hf_set : ∀ r, Finset.univ.image (fv r) = (v r).val)
    (hlex : ∀ r₁ r₂ : Fin m, r₁ < r₂ →
      ∃ d : Fin (n - 2), (∀ t < d, fv r₁ t = fv r₂ t) ∧ fv r₁ d < fv r₂ d) :
    ∀ r : Fin m, (triangulationEnum T (finCongr hcard r)).1 = v r := by
  have hv_mem : ∀ r : Fin m, v r ∈ T :=
    fun r ↦ hT ▸ Finset.mem_image_of_mem v (Finset.mem_univ r)
  have hsm : StrictMono (fun r : Fin m ↦ simplexLexKey (v r)) := fun r₁ r₂ hr ↦ by
    dsimp only
    rw [simplexLexKey_def, ofFinEmbEquiv_symm_coe_eq (v r₁) (fv r₁) (hf_mono r₁) (hf_set r₁),
      simplexLexKey_def, ofFinEmbEquiv_symm_coe_eq (v r₂) (fv r₂) (hf_mono r₂) (hf_set r₂)]
    exact hlex r₁ r₂ hr
  let e : Fin m ≃ T := Equiv.ofBijective (fun r ↦ ⟨v r, hv_mem r⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ hsm.injective (congr_arg simplexLexKey (Subtype.mk.inj h)),
        by rw [Fintype.card_fin, Fintype.card_coe, hcard]⟩)
  exact fun r ↦ (congr_arg Subtype.val (triangulationEnum_eq_of_strictMono e hsm hcard r)).symm
private lemma strictMono_pair_comp_finCongr {n m : ℕ} (hd : m = 2) {b₀ b₁ : Fin n}
    (hb : b₀ < b₁) : StrictMono (![b₀, b₁] ∘ finCongr hd) := by
  subst hd; intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all
private lemma vandermondeDet_comp_finCongr_symm {n m k : ℕ} (hd : m = k) {R : Type*} [CommRing R]
    (ζ : Fin n → R) (f : Fin m → Fin n) :
    vandermondeDet ζ f = vandermondeDet ζ (f ∘ (finCongr hd).symm) := by subst hd; rfl
private lemma pachnerMatrix_two_before_eq {n : ℕ} {F : Type*} [Field F]
    (m : PachnerMove n) (hd : (n - 1) / 2 = 2) (b₀ b₁ : Fin n) (hb_mono : b₀ < b₁)
    (hb_set : ({b₀, b₁} : Finset (Fin n)) = m.beforeVerts.val) (c : Fin (n / 2) → Fin n)
    (hc_mono : StrictMono c) (hc_set : Finset.univ.image c = m.afterVerts.val)
    (ζ : Fin n → F) (i : Fin (n / 2)) (j : Fin ((n - 1) / 2)) :
    pachnerMatrix m ζ i j =
      if (j : ℕ) = 0 then (ζ b₀ - ζ (c i.rev)) / (ζ b₀ - ζ b₁)
      else (ζ (c i.rev) - ζ b₁) / (ζ b₀ - ζ b₁) := by
  let bf : Fin ((n - 1) / 2) → Fin n := ![b₀, b₁] ∘ finCongr hd
  have hbf_img : Finset.univ.image bf = m.beforeVerts.val := by
    rw [← hb_set]; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, bf, Function.comp_apply]
    refine ⟨fun ⟨t, ht⟩ ↦ by subst ht; generalize finCongr hd t = t'; fin_cases t' <;> simp, ?_⟩
    rintro (rfl | rfl); exacts [⟨(finCongr hd).symm 0, by simp⟩, ⟨(finCongr hd).symm 1, by simp⟩]
  have hbe : (m.bEnum : Fin ((n - 1) / 2) → Fin n) = bf := PachnerMove.bEnum_def m ▸
    ofFinEmbEquiv_symm_coe_eq m.beforeVerts bf (strictMono_pair_comp_finCongr hd hb_mono) hbf_img
  have hce : (m.cEnum : Fin (n / 2) → Fin n) = c :=
    PachnerMove.cEnum_def m ▸ ofFinEmbEquiv_symm_coe_eq m.afterVerts c hc_mono hc_set
  rw [pachnerMatrix_apply_eq_vandermondeDet_update, hbe, hce,
    vandermondeDet_comp_finCongr_symm hd ζ, vandermondeDet_comp_finCongr_symm hd ζ,
    show bf ∘ (finCongr hd).symm = ![b₀, b₁] by ext t; simp [bf], vandermondeDet_pair]
  rcases (by have := j.isLt; omega : (j : ℕ) = 0 ∨ (j : ℕ) = 1) with hj0 | hj1
  · have hrev : j.rev = (finCongr hd).symm 1 := (finCongr hd).injective <| by
      rw [Equiv.apply_symm_apply]; ext; change (j.rev : ℕ) = 1; rw [Fin.val_rev]; omega
    rw [show Function.update bf j.rev (c i.rev) ∘ (finCongr hd).symm = ![b₀, c i.rev] by
        rw [hrev]; ext t; fin_cases t <;> simp [bf],
      vandermondeDet_pair, ite_eq_left_iff.mpr fun h ↦ absurd hj0 h,
      ← neg_div_neg_eq, neg_sub, neg_sub]
  · have hrev : j.rev = (finCongr hd).symm 0 := (finCongr hd).injective <| by
      rw [Equiv.apply_symm_apply]; ext; change (j.rev : ℕ) = 0; rw [Fin.val_rev]; omega
    rw [show Function.update bf j.rev (c i.rev) ∘ (finCongr hd).symm = ![c i.rev, b₁] by
        rw [hrev]; ext t; fin_cases t <;> simp [bf],
      vandermondeDet_pair, ite_eq_right_iff.mpr (by omega), ← neg_div_neg_eq, neg_sub, neg_sub]

private lemma simplex_val_eq_compl_pair_iff {n : ℕ} (s : Simplex n) {q x : Fin n} (hqx : q ≠ x) :
    s.val = ({q, x} : Finset (Fin n))ᶜ ↔ q ∉ s.val ∧ x ∉ s.val := by
  refine ⟨fun h ↦ by rw [h]; simp, fun ⟨hq, hx⟩ ↦ Finset.eq_of_subset_of_card_le
    (fun z hz ↦ by simp [show z ≠ q from fun e ↦ hq (e ▸ hz), show z ≠ x from fun e ↦ hx (e ▸ hz)])
    (by rw [Set.powersetCard.card_eq s, Finset.card_compl, Fintype.card_fin, Finset.card_pair hqx])⟩

private lemma simplex_eq_iff_subset {n : ℕ} (s₁ s₂ : Simplex n) : s₁ = s₂ ↔ s₁.val ⊆ s₂.val :=
  ⟨fun h ↦ h ▸ Finset.Subset.refl _, fun h ↦ Subtype.ext <|
    Finset.eq_of_subset_of_card_le h (by rw [Set.powersetCard.card_eq, Set.powersetCard.card_eq])⟩

private lemma eval_ext_two_before {n k_out k_in : ℕ} {F : Type*} [Field F]
    (hn : 2 ≤ n) (hd : (n - 1) / 2 = 2) (m : PachnerMove n) (T T_out : Finset (Simplex n))
    (happly : m.apply hn T = T_out)
    (v_out : Fin k_out → Simplex n) (fv_out : Fin k_out → Fin (n - 2) → Fin n)
    (v_in : Fin k_in → Simplex n) (fv_in : Fin k_in → Fin (n - 2) → Fin n)
    (e_out : Fin k_out ≃ Fin k_out) (e_in : Fin k_in ≃ Fin k_in)
    (b₀ b₁ : Fin n) (c : Fin (n / 2) → Fin n) (M : Matrix (Fin k_out) (Fin k_in) F)
    (hout_card : k_out = (m.apply hn T).card) (hin_card : k_in = T.card) (ζ : Fin n → F)
    (hM : ∀ r col, (let s_out := v_out (e_out r); let s_in := v_in (e_in col)
      if m.q ∉ s_out.val then
        if m.q ∉ s_in.val ∧ b₁ ∉ s_in.val then
          ∑ t : Fin (n / 2), if c t ∉ s_out.val then (ζ b₀ - ζ (c t)) / (ζ b₀ - ζ b₁) else 0
        else if m.q ∉ s_in.val ∧ b₀ ∉ s_in.val then
          ∑ t : Fin (n / 2), if c t ∉ s_out.val then (ζ (c t) - ζ b₁) / (ζ b₀ - ζ b₁) else 0
        else 0
      else if m.q ∈ s_in.val ∧ s_out.val ⊆ s_in.val then 1 else 0) = M r col)
    (hout_set : Finset.univ.image v_out = T_out := by decide)
    (hfout_mono : ∀ r, StrictMono (fv_out r) := by decide)
    (hfout_set : ∀ r, Finset.univ.image (fv_out r) = (v_out r).val := by decide)
    (hout_lex : ∀ r₁ r₂ : Fin k_out, r₁ < r₂ →
      ∃ d : Fin (n - 2), (∀ t < d, fv_out r₁ t = fv_out r₂ t) ∧ fv_out r₁ d < fv_out r₂ d :=
      by decide)
    (hin_set : Finset.univ.image v_in = T := by decide)
    (hfin_mono : ∀ r, StrictMono (fv_in r) := by decide)
    (hfin_set : ∀ r, Finset.univ.image (fv_in r) = (v_in r).val := by decide)
    (hin_lex : ∀ r₁ r₂ : Fin k_in, r₁ < r₂ →
      ∃ d : Fin (n - 2), (∀ t < d, fv_in r₁ t = fv_in r₂ t) ∧ fv_in r₁ d < fv_in r₂ d :=
      by decide)
    (hb_mono : b₀ < b₁ := by decide)
    (hb_set : ({b₀, b₁} : Finset (Fin n)) = m.beforeVerts.val := by decide)
    (hc_mono : StrictMono c := by decide)
    (hc_set : Finset.univ.image c = m.afterVerts.val := by decide) :
    (extendedPachnerMatrix hn m T ζ).submatrix
      (e_out.trans (finCongr hout_card)) (e_in.trans (finCongr hin_card)) = M := by
  have hout_set' : Finset.univ.image v_out = m.apply hn T := hout_set.trans happly.symm
  have henum_out := triangulationEnum_val_eq v_out fv_out hout_set' hout_card
    hfout_mono hfout_set hout_lex
  have henum_in := triangulationEnum_val_eq v_in fv_in hin_set hin_card hfin_mono hfin_set hin_lex
  let bf : Fin ((n - 1) / 2) → Fin n := ![b₀, b₁] ∘ finCongr hd
  have hbf_img : Finset.univ.image bf = m.beforeVerts.val := by
    rw [← hb_set]; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, bf, Function.comp_apply]
    refine ⟨fun ⟨t, ht⟩ ↦ by subst ht; generalize finCongr hd t = t'; fin_cases t' <;> simp, ?_⟩
    rintro (rfl | rfl); exacts [⟨(finCongr hd).symm 0, by simp⟩, ⟨(finCongr hd).symm 1, by simp⟩]
  have hbe : (m.bEnum : Fin ((n - 1) / 2) → Fin n) = bf := PachnerMove.bEnum_def m ▸
    ofFinEmbEquiv_symm_coe_eq m.beforeVerts bf (strictMono_pair_comp_finCongr hd hb_mono) hbf_img
  have hce : (m.cEnum : Fin (n / 2) → Fin n) = c :=
    PachnerMove.cEnum_def m ▸ ofFinEmbEquiv_symm_coe_eq m.afterVerts c hc_mono hc_set
  have hb0_mem : b₀ ∈ m.beforeVerts := by change b₀ ∈ m.beforeVerts.val; rw [← hb_set]; simp
  have hb1_mem : b₁ ∈ m.beforeVerts := by change b₁ ∈ m.beforeVerts.val; rw [← hb_set]; simp
  have hqb0 : m.q ≠ b₀ := fun h ↦ m.hq_before (h ▸ hb0_mem)
  have hqb1 : m.q ≠ b₁ := fun h ↦ m.hq_before (h ▸ hb1_mem)
  have hqc : ∀ t : Fin (n / 2), m.q ≠ c t := fun t h ↦ m.hq_after <| by
    change m.q ∈ m.afterVerts.val; rw [← hc_set, h]
    exact Finset.mem_image_of_mem c (Finset.mem_univ t)
  have hmem_out_iff : ∀ s ∈ m.apply hn T, s ∈ m.outFinset hn ↔ m.q ∉ s.val := fun s hs ↦ by
    refine ⟨fun h ↦ by obtain ⟨x, _, _, rfl⟩ := (m.mem_outFinset_iff hn).mp h; simp, fun hqn ↦ ?_⟩
    rcases (m.mem_apply_iff hn).mp hs with ⟨_, hnot_in⟩ | hout
    · obtain ⟨u, v, huv, rfl⟩ := exists_lt_simplexOmitting hn s
      have hquv : m.q = u ∨ m.q = v := by
        by_contra! hne; exact hqn ((mem_simplexOmitting_iff hn huv.ne).mpr hne)
      rcases hquv with rfl | rfl
      · by_cases hvb : v ∈ m.beforeVerts
        · exact absurd ((m.mem_inFinset_iff hn).mpr ⟨v, hvb, huv.ne, rfl⟩) hnot_in
        · exact (m.mem_outFinset_iff hn).mpr
            ⟨v, m.mem_afterVerts_iff.mpr ⟨huv.ne', hvb⟩, huv.ne, rfl⟩
      · by_cases hub : u ∈ m.beforeVerts
        · exact absurd ((m.mem_inFinset_iff hn).mpr
            ⟨u, hub, huv.ne', simplexOmitting_comm hn u m.q huv.ne⟩) hnot_in
        · exact (m.mem_outFinset_iff hn).mpr ⟨u, m.mem_afterVerts_iff.mpr ⟨huv.ne, hub⟩, huv.ne',
            simplexOmitting_comm hn u m.q huv.ne⟩
    · exact hout
  ext r col; rw [ ← hM r col, Matrix.submatrix_apply, Equiv.trans_apply, Equiv.trans_apply,
    extendedPachnerMatrix_apply, henum_out (e_out r), henum_in (e_in col)]
  set s_out := v_out (e_out r); set s_in := v_in (e_in col)
  have hs_out_mem : s_out ∈ m.apply hn T :=
    hout_set' ▸ Finset.mem_image_of_mem v_out (Finset.mem_univ _)
  by_cases hout : s_out ∈ m.outFinset hn
  · have hq_out : m.q ∉ s_out.val := (hmem_out_iff s_out hs_out_mem).mp hout
    simp only [hout, ↓reduceDIte, hq_out, not_false_eq_true, ↓reduceIte]
    let i₀ := (m.outSimplexEquiv hn).symm ⟨s_out, hout⟩
    have hi₀ : m.outSimplex hn i₀ = s_out := m.outSimplex_outSimplexEquiv_symm hn ⟨s_out, hout⟩
    have hs_out_val : s_out.val = ({m.q, c i₀.rev} : Finset (Fin n))ᶜ := by
      rw [← hi₀, PachnerMove.outSimplex_def, coe_simplexOmitting, congr_fun hce i₀.rev]
    have hsum_eval : ∀ g : Fin n → F,
        (∑ t : Fin (n / 2), if c t ∉ s_out.val then g (c t) else 0) = g (c i₀.rev) := fun g ↦ by
      rw [Finset.sum_eq_single i₀.rev]
      · exact ite_eq_left_iff.mpr fun h ↦
          absurd ((simplex_val_eq_compl_pair_iff s_out (hqc i₀.rev)).mp hs_out_val).2 h
      · intro t _ hne; refine ite_eq_right_iff.mpr fun hct ↦ absurd (hc_mono.injective ?_) hne
        have ht_val := (simplex_val_eq_compl_pair_iff s_out (hqc t)).mpr ⟨hq_out, hct⟩
        exact ((simplexOmitting_inj_right hn (hqc i₀.rev) (hqc t)).mp
          (Subtype.ext (hs_out_val.symm.trans ht_val))).symm
      · intro h; exact absurd (Finset.mem_univ _) h
    by_cases hin : s_in ∈ m.inFinset hn
    · simp only [hin, ↓reduceDIte]
      let j₀ := (m.inSimplexEquiv hn).symm ⟨s_in, hin⟩
      have hj₀ : m.inSimplex hn j₀ = s_in := m.inSimplex_inSimplexEquiv_symm hn ⟨s_in, hin⟩
      rw [pachnerMatrix_two_before_eq m hd b₀ b₁ hb_mono hb_set c hc_mono hc_set ζ i₀ j₀]
      rcases (by have := j₀.isLt; omega : (j₀ : ℕ) = 0 ∨ (j₀ : ℕ) = 1) with hj0 | hj1
      · have hrev : finCongr hd j₀.rev = 1 := by
          ext; change (j₀.rev : ℕ) = 1; rw [Fin.val_rev]; omega
        have hs_in_val : s_in.val = ({m.q, b₁} : Finset (Fin n))ᶜ := by
          rw [← hj₀, PachnerMove.inSimplex_def, coe_simplexOmitting, congr_fun hbe j₀.rev]
          simp [bf, hrev]
        have hp1 := (simplex_val_eq_compl_pair_iff s_in hqb1).mp hs_in_val
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hj0 h, ite_eq_left_iff.mpr fun h ↦ absurd hp1 h]
        exact (hsum_eval fun z ↦ (ζ b₀ - ζ z) / (ζ b₀ - ζ b₁)).symm
      · have hrev : finCongr hd j₀.rev = 0 := by
          ext; change (j₀.rev : ℕ) = 0; rw [Fin.val_rev]; omega
        have hs_in_val : s_in.val = ({m.q, b₀} : Finset (Fin n))ᶜ := by
          rw [← hj₀, PachnerMove.inSimplex_def, coe_simplexOmitting, congr_fun hbe j₀.rev]
          simp [bf, hrev]
        have hnot_b1 : ¬ (m.q ∉ s_in.val ∧ b₁ ∉ s_in.val) := fun h ↦ hb_mono.ne <|
          (simplexOmitting_inj_right hn hqb0 hqb1).mp <| Subtype.ext <|
            hs_in_val.symm.trans ((simplex_val_eq_compl_pair_iff s_in hqb1).mpr h)
        have hp0 := (simplex_val_eq_compl_pair_iff s_in hqb0).mp hs_in_val
        rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr fun h ↦ absurd h hnot_b1,
          ite_eq_left_iff.mpr fun h ↦ absurd hp0 h]
        exact (hsum_eval fun z ↦ (ζ z - ζ b₁) / (ζ b₀ - ζ b₁)).symm
    · simp only [hin, ↓reduceDIte]
      have hne1 : ¬ (m.q ∉ s_in.val ∧ b₁ ∉ s_in.val) := fun h ↦ hin <|
        (m.mem_inFinset_iff hn).mpr ⟨b₁, hb1_mem, hqb1,
          Subtype.ext ((simplex_val_eq_compl_pair_iff s_in hqb1).mpr h)⟩
      have hne0 : ¬ (m.q ∉ s_in.val ∧ b₀ ∉ s_in.val) := fun h ↦ hin <|
        (m.mem_inFinset_iff hn).mpr ⟨b₀, hb0_mem, hqb0,
          Subtype.ext ((simplex_val_eq_compl_pair_iff s_in hqb0).mpr h)⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1, ite_eq_right_iff.mpr fun h ↦ absurd h hne0]
  · have hq_out : m.q ∈ s_out.val := by
      by_contra hnot; exact hout ((hmem_out_iff s_out hs_out_mem).mpr hnot)
    simp only [hout, ↓reduceDIte, hq_out, not_true_eq_false, ↓reduceIte]
    by_cases heq : s_out = s_in
    · have hnot_in : s_in ∉ m.inFinset hn := fun h ↦ by
        obtain ⟨x, _, _, hs⟩ := (m.mem_inFinset_iff hn).mp h
        have hq_in : m.q ∈ s_in.val := heq ▸ hq_out; rw [hs] at hq_in; simp at hq_in
      have hq_in : m.q ∈ s_in.val := heq ▸ hq_out
      simp only [hnot_in, not_false_eq_true, heq, hq_in, Finset.Subset.rfl, and_self, ↓reduceIte]
    · have hnsub : ¬ s_out.val ⊆ s_in.val :=
        fun h ↦ heq ((simplex_eq_iff_subset s_out s_in).mpr h)
      simp only [heq, hnsub, and_false, ↓reduceIte]

private lemma extendedMoveSeqMatrix_two_eq {n k₀ k₁ k₂ : ℕ} {F : Type*} [Field F]
    (hn : 2 ≤ n) (ms : List (PachnerMove n)) (m₁ m₂ : PachnerMove n)
    (hms : ms = [m₁, m₂]) {T₀ T₁ T₂ : Finset (Simplex n)} (hT₀ : T₁ = initialTriangulation n)
    (h1 : m₁.apply hn T₁ = T₂) (_ : m₂.apply hn T₂ = T₀)
    (M₂ : Matrix (Fin k₂) (Fin k₁) F) (M₁ : Matrix (Fin k₁) (Fin k₀) F) (ζ : Fin n → F)
    (hM₁ : ∀ ho hi, (extendedPachnerMatrix hn m₁ T₁ ζ).submatrix (finCongr ho) (finCongr hi) = M₁)
    (hM₂ : ∀ ho hi, (extendedPachnerMatrix hn m₂ T₂ ζ).submatrix (finCongr ho) (finCongr hi) = M₂)
    (ho : k₂ = (applyMoves hn ms (initialTriangulation n)).card)
    (hi : k₀ = (initialTriangulation n).card) (hc₂ : k₁ = T₂.card := by decide) :
    (extendedMoveSeqMatrix hn ms (initialTriangulation n) ζ).submatrix
      (finCongr ho) (finCongr hi) = M₂ * M₁ := by
  subst hms; obtain rfl := hT₀.symm
  have ho' : k₂ = (applyMoves hn [m₂] (m₁.apply hn (initialTriangulation n))).card := ho
  have hm₁_card : k₁ = (m₁.apply hn (initialTriangulation n)).card := h1.symm ▸ hc₂
  change (extendedMoveSeqMatrix hn [m₂] (m₁.apply hn (initialTriangulation n)) ζ *
      extendedPachnerMatrix hn m₁ (initialTriangulation n) ζ).submatrix
      (finCongr ho') (finCongr hi) = M₂ * M₁
  rw [submatrix_mul_equiv _ _ (finCongr ho') (finCongr hm₁_card) (finCongr hi), hM₁]
  refine congrArg (· * M₁) ?_
  have hstep : ∀ (S : Finset (Simplex n)) (_ : S = T₂)
      (hoS : k₂ = (applyMoves hn [m₂] S).card) (hiS : k₁ = S.card),
      (extendedMoveSeqMatrix hn [m₂] S ζ).submatrix (finCongr hoS) (finCongr hiS) = M₂ := by
    intro S hS hoS hiS; subst hS; rw [extendedMoveSeqMatrix_singleton]; exact hM₂ hoS hiS
  exact hstep _ h1 ho' hm₁_card

private lemma extendedMoveSeqMatrix_three_eq {n k₀ k₁ k₂ k₃ : ℕ} {F : Type*} [Field F]
    (hn : 2 ≤ n) (ms : List (PachnerMove n)) (m₁ m₂ m₃ : PachnerMove n)
    (hms : ms = [m₁, m₂, m₃]) {T₀ T₁ T₂ T₃ : Finset (Simplex n)} (hT₀ : T₀ = initialTriangulation n)
    (h1 : m₁.apply hn T₀ = T₁) (h2 : m₂.apply hn T₁ = T₂) (_ : m₃.apply hn T₂ = T₃)
    (p₁ : Fin k₁ ≃ Fin k₁)
    (M₃ : Matrix (Fin k₃) (Fin k₂) F) (M₂ : Matrix (Fin k₂) (Fin k₁) F)
    (M₁ : Matrix (Fin k₁) (Fin k₀) F) (ζ : Fin n → F)
    (hM₁ : ∀ ho hi, (extendedPachnerMatrix hn m₁ T₀ ζ).submatrix
      (p₁.trans (finCongr ho)) (finCongr hi) = M₁)
    (hM₂ : ∀ ho hi, (extendedPachnerMatrix hn m₂ T₁ ζ).submatrix
      (finCongr ho) (p₁.trans (finCongr hi)) = M₂)
    (hM₃ : ∀ ho hi, (extendedPachnerMatrix hn m₃ T₂ ζ).submatrix
      (finCongr ho) (finCongr hi) = M₃)
    (ho : k₃ = (applyMoves hn ms (initialTriangulation n)).card)
    (hi : k₀ = (initialTriangulation n).card)
    (hc₁ : k₁ = T₁.card := by decide) (hc₂ : k₂ = T₂.card := by decide) :
    (extendedMoveSeqMatrix hn ms (initialTriangulation n) ζ).submatrix
      (finCongr ho) (finCongr hi) = M₃ * M₂ * M₁ := by
  subst hms; obtain rfl := hT₀.symm
  have ho₁ : k₃ = (applyMoves hn [m₂, m₃] (m₁.apply hn (initialTriangulation n))).card := ho
  have hm₁_card : k₁ = (m₁.apply hn (initialTriangulation n)).card := h1.symm ▸ hc₁
  change (extendedMoveSeqMatrix hn [m₂, m₃] (m₁.apply hn (initialTriangulation n)) ζ *
      extendedPachnerMatrix hn m₁ (initialTriangulation n) ζ).submatrix
      (finCongr ho₁) (finCongr hi) = M₃ * M₂ * M₁
  rw [submatrix_mul_equiv _ _ (finCongr ho₁) (p₁.trans (finCongr hm₁_card)) (finCongr hi), hM₁]
  refine congrArg (· * M₁) ?_
  have hstep1 : ∀ (S₁ : Finset (Simplex n)) (_ : S₁ = T₁)
      (hoS₁ : k₃ = (applyMoves hn [m₂, m₃] S₁).card) (hiS₁ : k₁ = S₁.card),
      (extendedMoveSeqMatrix hn [m₂, m₃] S₁ ζ).submatrix
        (finCongr hoS₁) (p₁.trans (finCongr hiS₁)) = M₃ * M₂ := by
    intro S₁ hS₁ hoS₁ hiS₁; subst hS₁
    have ho₂ : k₃ = (applyMoves hn [m₃] (m₂.apply hn S₁)).card := hoS₁
    have hm₂_card : k₂ = (m₂.apply hn S₁).card := h2.symm ▸ hc₂
    change (extendedMoveSeqMatrix hn [m₃] (m₂.apply hn S₁) ζ *
        extendedPachnerMatrix hn m₂ S₁ ζ).submatrix
        (finCongr ho₂) (p₁.trans (finCongr hiS₁)) = M₃ * M₂
    rw [submatrix_mul_equiv _ _ (finCongr ho₂) (finCongr hm₂_card) (p₁.trans (finCongr hiS₁)), hM₂]
    refine congrArg (· * M₂) ?_
    have hstep2 : ∀ (S₂ : Finset (Simplex n)) (_ : S₂ = T₂)
        (hoS₂ : k₃ = (applyMoves hn [m₃] S₂).card) (hiS₂ : k₂ = S₂.card),
        (extendedMoveSeqMatrix hn [m₃] S₂ ζ).submatrix (finCongr hoS₂) (finCongr hiS₂) = M₃ := by
      intro S₂ hS₂ hoS₂ hiS₂; subst hS₂; rw [extendedMoveSeqMatrix_singleton]; exact hM₃ hoS₂ hiS₂
    exact hstep2 _ h2 ho₂ hm₂_card
  exact hstep1 _ h1 ho₁ hm₁_card

/-! ### 1. Solving the pentagon equation -/

section Pentagon

/-- Explicit $3$-component vector associated to a triangle with parameters `ζ : Fin 3 → F`. -/
def pentagonTriangleVec {F : Type*} [Field F] (ζ : Fin 3 → F) : Fin 3 → F :=
  ![1 / ((ζ 0 - ζ 1) * (ζ 0 - ζ 2)), 1 / ((ζ 1 - ζ 0) * (ζ 1 - ζ 2)),
    1 / ((ζ 2 - ζ 0) * (ζ 2 - ζ 1))]
theorem pentagonTriangleVec_def {F : Type*} [Field F] (ζ : Fin 3 → F) : pentagonTriangleVec ζ =
    ![1 / ((ζ 0 - ζ 1) * (ζ 0 - ζ 2)), 1 / ((ζ 1 - ζ 0) * (ζ 1 - ζ 2)),
      1 / ((ζ 2 - ζ 0) * (ζ 2 - ζ 1))] := rfl
@[simp, grind =] theorem pentagonTriangleVec_zero {F : Type*} [Field F] (ζ : Fin 3 → F) :
    pentagonTriangleVec ζ 0 = 1 / ((ζ 0 - ζ 1) * (ζ 0 - ζ 2)) := rfl
@[simp, grind =] theorem pentagonTriangleVec_one {F : Type*} [Field F] (ζ : Fin 3 → F) :
    pentagonTriangleVec ζ 1 = 1 / ((ζ 1 - ζ 0) * (ζ 1 - ζ 2)) := rfl
@[simp, grind =] theorem pentagonTriangleVec_two {F : Type*} [Field F] (ζ : Fin 3 → F) :
    pentagonTriangleVec ζ 2 = 1 / ((ζ 2 - ζ 0) * (ζ 2 - ζ 1)) := rfl

/-- Zeroth-moment vanishing `f₁ + f₂ + f₃ = 0` for `pentagonTriangleVec` on distinct parameters. -/
theorem sum_pentagonTriangleVec_eq_zero {F : Type*} [Field F] {ζ : Fin 3 → F}
    (hζ : Function.Injective ζ) : ∑ i : Fin 3, pentagonTriangleVec ζ i = 0 := by
  have hs : ∀ i j : Fin 3, i ≠ j → ζ i - ζ j ≠ 0 := fun _ _ h ↦ sub_ne_zero.mpr (hζ.ne h)
  have := hs 0 1 (by decide); have := hs 0 2 (by decide); have := hs 1 0 (by decide)
  have := hs 1 2 (by decide); have := hs 2 0 (by decide); have := hs 2 1 (by decide)
  rw [Fin.sum_univ_three, pentagonTriangleVec_zero, pentagonTriangleVec_one,
    pentagonTriangleVec_two]; field_simp; ring

/-- First-moment vanishing `f₁ ζ₁ + f₂ ζ₂ + f₃ ζ₃ = 0` for `pentagonTriangleVec` on distinct
parameters. -/
theorem sum_pentagonTriangleVec_mul_eq_zero {F : Type*} [Field F] {ζ : Fin 3 → F}
    (hζ : Function.Injective ζ) : ∑ i : Fin 3, pentagonTriangleVec ζ i * ζ i = 0 := by
  have hs : ∀ i j : Fin 3, i ≠ j → ζ i - ζ j ≠ 0 := fun _ _ h ↦ sub_ne_zero.mpr (hζ.ne h)
  have := hs 0 1 (by decide); have := hs 0 2 (by decide); have := hs 1 0 (by decide)
  have := hs 1 2 (by decide); have := hs 2 0 (by decide); have := hs 2 1 (by decide)
  rw [Fin.sum_univ_three, pentagonTriangleVec_zero, pentagonTriangleVec_one,
    pentagonTriangleVec_two]; field_simp; ring

/-- Bridge between `pentagonTriangleVec` and `simplexVector` on any $2$-simplex of `Fin 5`. -/
theorem pentagonTriangleVec_eq_simplexVector {F : Type*} [Field F] (ζ : Fin 5 → F)
    (a : Fin 3 ↪o Fin 5) (i : Fin 3) :
    pentagonTriangleVec (ζ ∘ a) i =
      simplexVector (Set.powersetCard.ofFinEmbEquiv a) ζ (a i) := by
  let s : Simplex 5 := Set.powersetCard.ofFinEmbEquiv a
  have hs : Set.powersetCard.ofFinEmbEquiv.symm s = a := Equiv.symm_apply_apply _ a
  have h := simplexVector_ofFinEmbEquiv_symm_apply (by decide : 3 ≤ 5) s ζ i
  rw [hs, tupleF_five, moveToFront_succ, tupleG_cons, Fin.prod_univ_two] at h
  change pentagonTriangleVec (ζ ∘ a) i = simplexVector s ζ (a i); rw [h]
  fin_cases i <;>
    simp only [pentagonTriangleVec_def, Matrix.cons_val_zero', Matrix.cons_val_succ',
      Function.comp_apply, one_div] <;> dsimp [Fin.succAbove]

/-- Explicit $2 \times 2$ matrix associated to the Pachner $2$-$2$ move on a quadrilateral. -/
def pachner22Matrix {F : Type*} [Field F] (ζ : Fin 4 → F) : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of ![![(ζ 1 - ζ 2) / (ζ 1 - ζ 3), (ζ 2 - ζ 3) / (ζ 1 - ζ 3)],
    ![(ζ 1 - ζ 0) / (ζ 1 - ζ 3), (ζ 0 - ζ 3) / (ζ 1 - ζ 3)]]
theorem pachner22Matrix_def {F : Type*} [Field F] (ζ : Fin 4 → F) : pachner22Matrix ζ =
    Matrix.of ![![(ζ 1 - ζ 2) / (ζ 1 - ζ 3), (ζ 2 - ζ 3) / (ζ 1 - ζ 3)],
      ![(ζ 1 - ζ 0) / (ζ 1 - ζ 3), (ζ 0 - ζ 3) / (ζ 1 - ζ 3)]] := rfl

/-- Each row of `pachner22Matrix ζ` sums to `1` when `ζ : Fin 4 → F` is injective. -/
theorem row_sum_pachner22Matrix {F : Type*} [Field F] {ζ : Fin 4 → F}
    (hζ : Function.Injective ζ) (i : Fin 2) : ∑ j : Fin 2, pachner22Matrix ζ i j = 1 := by
  have := sub_ne_zero.mpr (hζ.ne (by decide : (1 : Fin 4) ≠ 3))
  fin_cases i <;> rw [Fin.sum_univ_two, pachner22Matrix_def] <;> dsimp <;> field_simp <;> ring

/-- Exact determinant formula `(ζ 0 - ζ 2) / (ζ 1 - ζ 3)` for `pachner22Matrix ζ`. -/
theorem det_pachner22Matrix {F : Type*} [Field F] {ζ : Fin 4 → F} (hζ : Function.Injective ζ) :
    (pachner22Matrix ζ).det = (ζ 0 - ζ 2) / (ζ 1 - ζ 3) := by
  have := sub_ne_zero.mpr (hζ.ne (by decide : (1 : Fin 4) ≠ 3))
  rw [pachner22Matrix_def, Matrix.det_fin_two]; dsimp; field_simp; ring

/-- The determinant of `pachner22Matrix ζ` is a unit when `ζ : Fin 4 → F` is injective. -/
theorem isUnit_det_pachner22Matrix {F : Type*} [Field F] {ζ : Fin 4 → F}
    (hζ : Function.Injective ζ) : IsUnit (pachner22Matrix ζ).det := by
  rw [det_pachner22Matrix hζ]
  exact IsUnit.mk0 _ (div_ne_zero
    (sub_ne_zero.mpr (hζ.ne (by decide))) (sub_ne_zero.mpr (hζ.ne (by decide))))

/-- `pachner22Matrix ζ` is invertible as a $2 \times 2$ matrix when `ζ : Fin 4 → F` is injective. -/
theorem isUnit_pachner22Matrix {F : Type*} [Field F] {ζ : Fin 4 → F}
    (hζ : Function.Injective ζ) : IsUnit (pachner22Matrix ζ) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_pachner22Matrix hζ)

/-- Input $2 \times 4$ triangle-vector matrix on quadrilateral `0123` (`012` and `023`). -/
def pentagonQuadInMatrix {F : Type*} [Field F] (ζ : Fin 4 → F) : Matrix (Fin 2) (Fin 4) F :=
  let f012 := pentagonTriangleVec ![ζ 0, ζ 1, ζ 2]; let f023 := pentagonTriangleVec ![ζ 0, ζ 2, ζ 3]
  Matrix.of ![![f012 0, f012 1, f012 2, 0], ![f023 0, 0, f023 1, f023 2]]
theorem pentagonQuadInMatrix_def {F : Type*} [Field F] (ζ : Fin 4 → F) : pentagonQuadInMatrix ζ =
    let f012 := pentagonTriangleVec ![ζ 0, ζ 1, ζ 2]
    let f023 := pentagonTriangleVec ![ζ 0, ζ 2, ζ 3]
    Matrix.of ![![f012 0, f012 1, f012 2, 0], ![f023 0, 0, f023 1, f023 2]] := rfl
/-- Output $2 \times 4$ triangle-vector matrix on quadrilateral `0123` (`013` and `123`). -/
def pentagonQuadOutMatrix {F : Type*} [Field F] (ζ : Fin 4 → F) : Matrix (Fin 2) (Fin 4) F :=
  let f013 := pentagonTriangleVec ![ζ 0, ζ 1, ζ 3]; let f123 := pentagonTriangleVec ![ζ 1, ζ 2, ζ 3]
  Matrix.of ![![f013 0, f013 1, 0, f013 2], ![0, f123 0, f123 1, f123 2]]
theorem pentagonQuadOutMatrix_def {F : Type*} [Field F] (ζ : Fin 4 → F) : pentagonQuadOutMatrix ζ =
    let f013 := pentagonTriangleVec ![ζ 0, ζ 1, ζ 3]
    let f123 := pentagonTriangleVec ![ζ 1, ζ 2, ζ 3]
    Matrix.of ![![f013 0, f013 1, 0, f013 2], ![0, f123 0, f123 1, f123 2]] := rfl

/-- Explicit $2 \times 4$ local Pachner $2$-$2$ matrix-vector relation (`012, 023 → 013, 123`). -/
theorem pachner22Matrix_mul_pentagonQuadInMatrix {F : Type*} [Field F] {ζ : Fin 4 → F}
    (hζ : Function.Injective ζ) :
    pachner22Matrix ζ * pentagonQuadInMatrix ζ = pentagonQuadOutMatrix ζ := by
  have hs : ∀ i j : Fin 4, i ≠ j → ζ i - ζ j ≠ 0 := fun _ _ h ↦ sub_ne_zero.mpr (hζ.ne h)
  have := hs 0 1 (by decide); have := hs 0 2 (by decide); have := hs 0 3 (by decide)
  have := hs 1 0 (by decide); have := hs 1 2 (by decide); have := hs 1 3 (by decide)
  have := hs 2 0 (by decide); have := hs 2 1 (by decide); have := hs 2 3 (by decide)
  have := hs 3 0 (by decide); have := hs 3 1 (by decide); have := hs 3 2 (by decide)
  ext i j; fin_cases i <;> fin_cases j <;>
    rw [Matrix.mul_apply, Fin.sum_univ_two, pachner22Matrix_def, pentagonQuadInMatrix_def,
      pentagonQuadOutMatrix_def] <;> dsimp [pentagonTriangleVec_def] <;> field_simp <;> ring

/-- Bridge from `pachnerMatrix` at `n = 5, q = 4` (`pivotMove 4`) to `pachner22Matrix`. -/
theorem pachnerMatrix_pivotMove_four_eq_pachner22Matrix {F : Type*} [Field F] (ζ : Fin 5 → F) :
    pachnerMatrix (pivotMove (4 : Fin 5)) ζ = pachner22Matrix (ζ ∘ Fin.castSucc) := by
  ext i j
  rw [pachnerMatrix_two_before_eq (pivotMove (4 : Fin 5)) rfl 1 3 (by decide) (by decide)
    ![0, 2] (by decide) (by decide) ζ i j]
  fin_cases i <;> fin_cases j <;> rfl

/-- Square-matrix bridge from `oddPachnerMatrixSquare` at `n = 5, q = 4` to `pachner22Matrix`. -/
theorem oddPachnerMatrixSquare_pivotMove_four_eq_pachner22Matrix {F : Type*} [Field F]
    (ζ : Fin 5 → F) :
    oddPachnerMatrixSquare rfl (pivotMove (4 : Fin 5)) ζ = pachner22Matrix (ζ ∘ Fin.castSucc) :=
  pachnerMatrix_pivotMove_four_eq_pachner22Matrix ζ

/-- Constructor for a $2$-simplex on `Fin 5` from an explicit $3$-element vertex finset. -/
def pentagonSimplex (s : Finset (Fin 5)) (hs : s.card = 3 := by decide) : Simplex 5 :=
  Set.powersetCard.ofCard hs
theorem pentagonSimplex_def (s : Finset (Fin 5)) (hs : s.card = 3) :
    pentagonSimplex s hs = Set.powersetCard.ofCard hs := rfl
@[simp, grind =] theorem coe_pentagonSimplex (s : Finset (Fin 5)) (hs : s.card = 3) :
    (pentagonSimplex s hs : Finset (Fin 5)) = s := rfl

/-- Pentagon triangulation `(1)`: `{012, 023, 034}`. -/
def pentagonTri1 : Finset (Simplex 5) :=
  {pentagonSimplex {0, 1, 2}, pentagonSimplex {0, 2, 3}, pentagonSimplex {0, 3, 4}}
/-- Pentagon triangulation `(2)`: `{012, 024, 234}`. -/
def pentagonTri2 : Finset (Simplex 5) :=
  {pentagonSimplex {0, 1, 2}, pentagonSimplex {0, 2, 4}, pentagonSimplex {2, 3, 4}}
/-- Pentagon triangulation `(3)`: `{013, 123, 034}`. -/
def pentagonTri3 : Finset (Simplex 5) :=
  {pentagonSimplex {0, 1, 3}, pentagonSimplex {1, 2, 3}, pentagonSimplex {0, 3, 4}}
/-- Pentagon triangulation `(4)`: `{014, 123, 134}`. -/
def pentagonTri4 : Finset (Simplex 5) :=
  {pentagonSimplex {0, 1, 4}, pentagonSimplex {1, 2, 3}, pentagonSimplex {1, 3, 4}}
/-- Pentagon triangulation `(5)`: `{014, 124, 234}`. -/
def pentagonTri5 : Finset (Simplex 5) :=
  {pentagonSimplex {0, 1, 4}, pentagonSimplex {1, 2, 4}, pentagonSimplex {2, 3, 4}}
/-- Pentagon triangulation `(1)` coincides with `initialTriangulation 5`. -/
theorem pentagonTri1_eq_initialTriangulation : pentagonTri1 = initialTriangulation 5 := by decide
/-- Pentagon triangulation `(5)` coincides with `finalTriangulation 5`. -/
theorem pentagonTri5_eq_finalTriangulation : pentagonTri5 = finalTriangulation 5 := by decide
/-- Explicit move list `lhsMoves 5 = [pivotMove 1, pivotMove 3]`. -/
theorem lhsMoves_five_eq : lhsMoves 5 = [pivotMove 1, pivotMove 3] := rfl
/-- Explicit move list `rhsMoves 5 = [pivotMove 4, pivotMove 2, zeroMove _]`. -/
theorem rhsMoves_five_eq : rhsMoves 5 = [pivotMove 4, pivotMove 2, zeroMove (by decide)] := rfl
/-- First pentagon LHS move `(1) → (2)` via `pivotMove 1`. -/
theorem apply_pentagon_lhs1 : (pivotMove 1).apply (by decide) pentagonTri1 = pentagonTri2 :=
  by decide
/-- Second pentagon LHS move `(2) → (5)` via `pivotMove 3`. -/
theorem apply_pentagon_lhs2 : (pivotMove 3).apply (by decide) pentagonTri2 = pentagonTri5 :=
  by decide
/-- First pentagon RHS move `(1) → (3)` via `pivotMove 4`. -/
theorem apply_pentagon_rhs1 : (pivotMove 4).apply (by decide) pentagonTri1 = pentagonTri3 :=
  by decide
/-- Second pentagon RHS move `(3) → (4)` via `pivotMove 2`. -/
theorem apply_pentagon_rhs2 : (pivotMove 2).apply (by decide) pentagonTri3 = pentagonTri4 :=
  by decide
/-- Third pentagon RHS move `(4) → (5)` via `zeroMove`. -/
theorem apply_pentagon_rhs3 :
    (zeroMove (by decide : 1 ≤ 5)).apply (by decide) pentagonTri4 = pentagonTri5 := by decide

/-- First (leftmost) $3 \times 3$ matrix on the pentagon RHS, extending `(4) → (5)`. -/
def pentagonRhs1 {F : Type*} [Field F] (ζ : Fin 5 → F) : Matrix (Fin 3) (Fin 3) F :=
  Matrix.of ![![1, 0, 0], ![0, (ζ 2 - ζ 3) / (ζ 2 - ζ 4), (ζ 3 - ζ 4) / (ζ 2 - ζ 4)],
    ![0, (ζ 2 - ζ 1) / (ζ 2 - ζ 4), (ζ 1 - ζ 4) / (ζ 2 - ζ 4)]]
theorem pentagonRhs1_def {F : Type*} [Field F] (ζ : Fin 5 → F) : pentagonRhs1 ζ =
    Matrix.of ![![1, 0, 0], ![0, (ζ 2 - ζ 3) / (ζ 2 - ζ 4), (ζ 3 - ζ 4) / (ζ 2 - ζ 4)],
      ![0, (ζ 2 - ζ 1) / (ζ 2 - ζ 4), (ζ 1 - ζ 4) / (ζ 2 - ζ 4)]] := rfl
/-- Second (middle) $3 \times 3$ matrix on the pentagon RHS, extending `(3) → (4)`. -/
def pentagonRhs2 {F : Type*} [Field F] (ζ : Fin 5 → F) : Matrix (Fin 3) (Fin 3) F :=
  Matrix.of ![![(ζ 1 - ζ 3) / (ζ 1 - ζ 4), 0, (ζ 3 - ζ 4) / (ζ 1 - ζ 4)], ![0, 1, 0],
    ![(ζ 1 - ζ 0) / (ζ 1 - ζ 4), 0, (ζ 0 - ζ 4) / (ζ 1 - ζ 4)]]
theorem pentagonRhs2_def {F : Type*} [Field F] (ζ : Fin 5 → F) : pentagonRhs2 ζ =
    Matrix.of ![![(ζ 1 - ζ 3) / (ζ 1 - ζ 4), 0, (ζ 3 - ζ 4) / (ζ 1 - ζ 4)], ![0, 1, 0],
      ![(ζ 1 - ζ 0) / (ζ 1 - ζ 4), 0, (ζ 0 - ζ 4) / (ζ 1 - ζ 4)]] := rfl
/-- Third (rightmost) $3 \times 3$ matrix on the pentagon RHS, extending `(1) → (3)`. -/
def pentagonRhs3 {F : Type*} [Field F] (ζ : Fin 5 → F) : Matrix (Fin 3) (Fin 3) F :=
  Matrix.of ![![(ζ 1 - ζ 2) / (ζ 1 - ζ 3), (ζ 2 - ζ 3) / (ζ 1 - ζ 3), 0],
    ![(ζ 1 - ζ 0) / (ζ 1 - ζ 3), (ζ 0 - ζ 3) / (ζ 1 - ζ 3), 0], ![0, 0, 1]]
theorem pentagonRhs3_def {F : Type*} [Field F] (ζ : Fin 5 → F) : pentagonRhs3 ζ =
    Matrix.of ![![(ζ 1 - ζ 2) / (ζ 1 - ζ 3), (ζ 2 - ζ 3) / (ζ 1 - ζ 3), 0],
      ![(ζ 1 - ζ 0) / (ζ 1 - ζ 3), (ζ 0 - ζ 3) / (ζ 1 - ζ 3), 0], ![0, 0, 1]] := rfl
/-- Literal printed first $3 \times 3$ matrix on the pentagon LHS (transposed active block). -/
def pentagonPrintedLhs1 {F : Type*} [Field F] (ζ : Fin 5 → F) : Matrix (Fin 3) (Fin 3) F :=
  Matrix.of ![![(ζ 2 - ζ 1) / (ζ 4 - ζ 1), (ζ 0 - ζ 1) / (ζ 4 - ζ 1), 0],
    ![(ζ 2 - ζ 4) / (ζ 1 - ζ 4), (ζ 0 - ζ 4) / (ζ 1 - ζ 4), 0], ![0, 0, 1]]
theorem pentagonPrintedLhs1_def {F : Type*} [Field F] (ζ : Fin 5 → F) : pentagonPrintedLhs1 ζ =
    Matrix.of ![![(ζ 2 - ζ 1) / (ζ 4 - ζ 1), (ζ 0 - ζ 1) / (ζ 4 - ζ 1), 0],
      ![(ζ 2 - ζ 4) / (ζ 1 - ζ 4), (ζ 0 - ζ 4) / (ζ 1 - ζ 4), 0], ![0, 0, 1]] := rfl
/-- Literal printed second $3 \times 3$ matrix on the pentagon LHS (transposed active block). -/
def pentagonPrintedLhs2 {F : Type*} [Field F] (ζ : Fin 5 → F) : Matrix (Fin 3) (Fin 3) F :=
  Matrix.of ![![1, 0, 0], ![0, (ζ 3 - ζ 2) / (ζ 4 - ζ 2), (ζ 0 - ζ 2) / (ζ 4 - ζ 2)],
    ![0, (ζ 3 - ζ 4) / (ζ 2 - ζ 4), (ζ 0 - ζ 4) / (ζ 2 - ζ 4)]]
theorem pentagonPrintedLhs2_def {F : Type*} [Field F] (ζ : Fin 5 → F) : pentagonPrintedLhs2 ζ =
    Matrix.of ![![1, 0, 0], ![0, (ζ 3 - ζ 2) / (ζ 4 - ζ 2), (ζ 0 - ζ 2) / (ζ 4 - ζ 2)],
      ![0, (ζ 3 - ζ 4) / (ζ 2 - ζ 4), (ζ 0 - ζ 4) / (ζ 2 - ζ 4)]] := rfl
/-- Repaired extended $3 \times 3$ matrix for `(2) → (5)` (`pivotMove 3`). -/
def pentagonLhs1 {F : Type*} [Field F] (ζ : Fin 5 → F) : Matrix (Fin 3) (Fin 3) F :=
  Matrix.of ![![(ζ 1 - ζ 2) / (ζ 1 - ζ 4), (ζ 2 - ζ 4) / (ζ 1 - ζ 4), 0],
    ![(ζ 1 - ζ 0) / (ζ 1 - ζ 4), (ζ 0 - ζ 4) / (ζ 1 - ζ 4), 0], ![0, 0, 1]]
theorem pentagonLhs1_def {F : Type*} [Field F] (ζ : Fin 5 → F) : pentagonLhs1 ζ =
    Matrix.of ![![(ζ 1 - ζ 2) / (ζ 1 - ζ 4), (ζ 2 - ζ 4) / (ζ 1 - ζ 4), 0],
      ![(ζ 1 - ζ 0) / (ζ 1 - ζ 4), (ζ 0 - ζ 4) / (ζ 1 - ζ 4), 0], ![0, 0, 1]] := rfl
/-- Repaired extended $3 \times 3$ matrix for `(1) → (2)` (`pivotMove 1`). -/
def pentagonLhs2 {F : Type*} [Field F] (ζ : Fin 5 → F) : Matrix (Fin 3) (Fin 3) F :=
  Matrix.of ![![1, 0, 0], ![0, (ζ 2 - ζ 3) / (ζ 2 - ζ 4), (ζ 3 - ζ 4) / (ζ 2 - ζ 4)],
    ![0, (ζ 2 - ζ 0) / (ζ 2 - ζ 4), (ζ 0 - ζ 4) / (ζ 2 - ζ 4)]]
theorem pentagonLhs2_def {F : Type*} [Field F] (ζ : Fin 5 → F) : pentagonLhs2 ζ =
    Matrix.of ![![1, 0, 0], ![0, (ζ 2 - ζ 3) / (ζ 2 - ζ 4), (ζ 3 - ζ 4) / (ζ 2 - ζ 4)],
      ![0, (ζ 2 - ζ 0) / (ζ 2 - ζ 4), (ζ 0 - ζ 4) / (ζ 2 - ζ 4)]] := rfl

/-- Injectivity of the rational evaluation tuple `![1, 2, 3, 4, 5] : Fin 5 → ℚ`. -/
theorem pentagon_ratZeta_injective : Function.Injective (![1, 2, 3, 4, 5] : Fin 5 → ℚ) := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all

/-- Row `0` of `pentagonPrintedLhs1` fails the unit-row-sum property at `![1, 2, 3, 4, 5]`. -/
theorem pentagon_row_sum_printedLhs1_ne_one_rat :
    ∑ j : Fin 3, pentagonPrintedLhs1 (![1, 2, 3, 4, 5] : Fin 5 → ℚ) 0 j ≠ 1 := by
  rw [Fin.sum_univ_three, pentagonPrintedLhs1_def]; norm_num

/-- **Erratum disproof**: over `ℚ` at `ζ = ![1, 2, 3, 4, 5]`, the printed pentagon LHS product
does not equal the pentagon RHS product. -/
theorem pentagon_printedLhs_mul_ne_rhs_rat :
    let ζ : Fin 5 → ℚ := ![1, 2, 3, 4, 5]
    pentagonPrintedLhs1 ζ * pentagonPrintedLhs2 ζ ≠
      pentagonRhs1 ζ * pentagonRhs2 ζ * pentagonRhs3 ζ := by
  intro ζ h; have h01 := congr_arg (fun M : Matrix (Fin 3) (Fin 3) ℚ ↦ M 0 1) h
  simp only [Matrix.mul_apply, Fin.sum_univ_three, pentagonPrintedLhs1_def,
    pentagonPrintedLhs2_def, pentagonRhs1_def, pentagonRhs2_def, pentagonRhs3_def,
    Matrix.of_apply, Matrix.cons_val, ζ] at h01; norm_num at h01

/-- **Sharp repaired pentagon equation**: over any field `F` and for all injective `ζ : Fin 5 → F`,
`pentagonLhs1 ζ * pentagonLhs2 ζ = pentagonRhs1 ζ * pentagonRhs2 ζ * pentagonRhs3 ζ`. -/
theorem pentagon_lhs_mul_eq_rhs {F : Type*} [Field F] {ζ : Fin 5 → F}
    (hζ : Function.Injective ζ) :
    pentagonLhs1 ζ * pentagonLhs2 ζ = pentagonRhs1 ζ * pentagonRhs2 ζ * pentagonRhs3 ζ := by
  have := sub_ne_zero.mpr (hζ.ne (by decide : (1 : Fin 5) ≠ 3))
  have := sub_ne_zero.mpr (hζ.ne (by decide : (1 : Fin 5) ≠ 4))
  have := sub_ne_zero.mpr (hζ.ne (by decide : (2 : Fin 5) ≠ 4))
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, pentagonLhs1_def, pentagonLhs2_def,
      pentagonRhs1_def, pentagonRhs2_def, pentagonRhs3_def, Matrix.of_apply,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val, zero_mul, mul_zero,
      one_mul, mul_one, add_zero, zero_add] <;> field_simp <;> ring

private def pentagonVec1 : Fin 3 → Simplex 5 :=
  ![pentagonSimplex {0, 1, 2}, pentagonSimplex {0, 2, 3}, pentagonSimplex {0, 3, 4}]
private def pentagonVec2 : Fin 3 → Simplex 5 :=
  ![pentagonSimplex {0, 1, 2}, pentagonSimplex {0, 2, 4}, pentagonSimplex {2, 3, 4}]
private def pentagonVec3 : Fin 3 → Simplex 5 :=
  ![pentagonSimplex {0, 1, 3}, pentagonSimplex {0, 3, 4}, pentagonSimplex {1, 2, 3}]
private def pentagonVec4 : Fin 3 → Simplex 5 :=
  ![pentagonSimplex {0, 1, 4}, pentagonSimplex {1, 2, 3}, pentagonSimplex {1, 3, 4}]
private def pentagonVec5 : Fin 3 → Simplex 5 :=
  ![pentagonSimplex {0, 1, 4}, pentagonSimplex {1, 2, 4}, pentagonSimplex {2, 3, 4}]

/-- `pentagonLhs2 ζ` coincides with `extendedPachnerMatrix` for `pivotMove 1` on `pentagonTri1`. -/
theorem extendedPachnerMatrix_pentagonLhs2 {F : Type*} [Field F] (ζ : Fin 5 → F) :
    (extendedPachnerMatrix (by decide) (pivotMove (1 : Fin 5)) pentagonTri1 ζ).submatrix
      (finCongr (by rw [apply_pentagon_lhs1]; decide)) (finCongr (by decide)) = pentagonLhs2 ζ :=
  eval_ext_two_before (by decide) rfl _ _ _ apply_pentagon_lhs1 pentagonVec2
    ![![0, 1, 2], ![0, 2, 4], ![2, 3, 4]] pentagonVec1 ![![0, 1, 2], ![0, 2, 3], ![0, 3, 4]]
    (Equiv.refl _) (Equiv.refl _) 2 4 ![0, 3] _ (by rw [apply_pentagon_lhs1]; decide) (by decide) ζ
    fun r c ↦ by
      fin_cases r <;> fin_cases c <;>
        simp only [Equiv.refl_apply, pentagonVec2, pentagonVec1, pentagonLhs2_def, Matrix.of_apply,
          Matrix.cons_val_zero', Matrix.cons_val_succ', coe_pentagonSimplex, pivotMove_q] <;>
        simp [Fin.sum_univ_two]
/-- `pentagonLhs1 ζ` coincides with `extendedPachnerMatrix` for `pivotMove 3` on `pentagonTri2`. -/
theorem extendedPachnerMatrix_pentagonLhs1 {F : Type*} [Field F] (ζ : Fin 5 → F) :
    (extendedPachnerMatrix (by decide) (pivotMove (3 : Fin 5)) pentagonTri2 ζ).submatrix
      (finCongr (by rw [apply_pentagon_lhs2]; decide)) (finCongr (by decide)) = pentagonLhs1 ζ :=
  eval_ext_two_before (by decide) rfl _ _ _ apply_pentagon_lhs2 pentagonVec5
    ![![0, 1, 4], ![1, 2, 4], ![2, 3, 4]] pentagonVec2 ![![0, 1, 2], ![0, 2, 4], ![2, 3, 4]]
    (Equiv.refl _) (Equiv.refl _) 1 4 ![0, 2] _ (by rw [apply_pentagon_lhs2]; decide) (by decide) ζ
    fun r c ↦ by
      fin_cases r <;> fin_cases c <;>
        simp only [Equiv.refl_apply, pentagonVec5, pentagonVec2, pentagonLhs1_def, Matrix.of_apply,
          Matrix.cons_val_zero', Matrix.cons_val_succ', coe_pentagonSimplex, pivotMove_q] <;>
        simp [Fin.sum_univ_two]
/-- `pentagonRhs1 ζ` coincides with `extendedPachnerMatrix` for `zeroMove` on `pentagonTri4`. -/
theorem extendedPachnerMatrix_pentagonRhs1 {F : Type*} [Field F] (ζ : Fin 5 → F) :
    (extendedPachnerMatrix (by decide) (zeroMove (by decide : 1 ≤ 5)) pentagonTri4 ζ).submatrix
      (finCongr (by rw [apply_pentagon_rhs3]; decide)) (finCongr (by decide)) = pentagonRhs1 ζ :=
  eval_ext_two_before (by decide) rfl _ _ _ apply_pentagon_rhs3 pentagonVec5
    ![![0, 1, 4], ![1, 2, 4], ![2, 3, 4]] pentagonVec4 ![![0, 1, 4], ![1, 2, 3], ![1, 3, 4]]
    (Equiv.refl _) (Equiv.refl _) 2 4 ![1, 3] _ (by rw [apply_pentagon_rhs3]; decide) (by decide) ζ
    fun r c ↦ by
      fin_cases r <;> fin_cases c <;>
        simp only [Equiv.refl_apply, pentagonVec5, pentagonVec4, pentagonRhs1_def, Matrix.of_apply,
          Matrix.cons_val_zero', Matrix.cons_val_succ', coe_pentagonSimplex, zeroMove_q] <;>
        simp [Fin.sum_univ_two]
/-- `pentagonRhs2 ζ` coincides with `extendedPachnerMatrix` for `pivotMove 2` on `pentagonTri3`
after transposing indices `1` and `2` of `pentagonTri3`. -/
theorem extendedPachnerMatrix_pentagonRhs2 {F : Type*} [Field F] (ζ : Fin 5 → F) :
    (extendedPachnerMatrix (by decide) (pivotMove (2 : Fin 5)) pentagonTri3 ζ).submatrix
      (finCongr (by rw [apply_pentagon_rhs2]; decide))
      ((Equiv.swap 1 2).trans (finCongr (by decide))) = pentagonRhs2 ζ :=
  eval_ext_two_before (by decide) rfl _ _ _ apply_pentagon_rhs2 pentagonVec4
    ![![0, 1, 4], ![1, 2, 3], ![1, 3, 4]] pentagonVec3 ![![0, 1, 3], ![0, 3, 4], ![1, 2, 3]]
    (Equiv.refl _) (Equiv.swap 1 2) 1 4 ![0, 3] _ (by rw [apply_pentagon_rhs2]; decide)
    (by decide) ζ fun r c ↦ by
      fin_cases r <;> fin_cases c <;>
        simp only [Equiv.refl_apply, Equiv.swap_apply_def, pentagonVec4, pentagonVec3,
          pentagonRhs2_def, Matrix.of_apply, Matrix.cons_val_zero', Matrix.cons_val_succ',
          coe_pentagonSimplex, pivotMove_q] <;> simp [Fin.sum_univ_two]
/-- `pentagonRhs3 ζ` coincides with `extendedPachnerMatrix` for `pivotMove 4` on `pentagonTri1`
after transposing output indices `1` and `2` of `pentagonTri3`. -/
theorem extendedPachnerMatrix_pentagonRhs3 {F : Type*} [Field F] (ζ : Fin 5 → F) :
    (extendedPachnerMatrix (by decide) (pivotMove (4 : Fin 5)) pentagonTri1 ζ).submatrix
      ((Equiv.swap 1 2).trans (finCongr (by rw [apply_pentagon_rhs1]; decide)))
      (finCongr (by decide)) = pentagonRhs3 ζ :=
  eval_ext_two_before (by decide) rfl _ _ _ apply_pentagon_rhs1 pentagonVec3
    ![![0, 1, 3], ![0, 3, 4], ![1, 2, 3]] pentagonVec1 ![![0, 1, 2], ![0, 2, 3], ![0, 3, 4]]
    (Equiv.swap 1 2) (Equiv.refl _) 1 3 ![0, 2] _ (by rw [apply_pentagon_rhs1]; decide)
    (by decide) ζ fun r c ↦ by
      fin_cases r <;> fin_cases c <;>
        simp only [Equiv.refl_apply, Equiv.swap_apply_def, pentagonVec3, pentagonVec1,
          pentagonRhs3_def, Matrix.of_apply, Matrix.cons_val_zero', Matrix.cons_val_succ',
          coe_pentagonSimplex, pivotMove_q] <;> simp [Fin.sum_univ_two]
/-- `extendedMoveSeqMatrix` along `lhsMoves 5` from `initialTriangulation 5` equals
`pentagonLhs1 ζ * pentagonLhs2 ζ`. -/
theorem extendedMoveSeqMatrix_lhsMoves_five {F : Type*} [Field F] (ζ : Fin 5 → F) :
    (extendedMoveSeqMatrix (by decide : 2 ≤ 5) (lhsMoves 5) (initialTriangulation 5) ζ).submatrix
      (finCongr (by rw [applyMoves_lhsMoves (by decide), card_finalTriangulation (by decide)]))
      (finCongr (by rw [card_initialTriangulation (by decide)])) =
      pentagonLhs1 ζ * pentagonLhs2 ζ :=
  extendedMoveSeqMatrix_two_eq (by decide) (lhsMoves 5) (pivotMove 1) (pivotMove 3)
    lhsMoves_five_eq pentagonTri1_eq_initialTriangulation apply_pentagon_lhs1 apply_pentagon_lhs2
    (pentagonLhs1 ζ) (pentagonLhs2 ζ) ζ
    (fun _ _ ↦ extendedPachnerMatrix_pentagonLhs2 ζ)
    (fun _ _ ↦ extendedPachnerMatrix_pentagonLhs1 ζ) _ _
/-- `extendedMoveSeqMatrix` along `rhsMoves 5` from `initialTriangulation 5` equals
`pentagonRhs1 ζ * pentagonRhs2 ζ * pentagonRhs3 ζ`. -/
theorem extendedMoveSeqMatrix_rhsMoves_five {F : Type*} [Field F] (ζ : Fin 5 → F) :
    (extendedMoveSeqMatrix (by decide : 2 ≤ 5) (rhsMoves 5) (initialTriangulation 5) ζ).submatrix
      (finCongr (by rw [applyMoves_rhsMoves (by decide), card_finalTriangulation (by decide)]))
      (finCongr (by rw [card_initialTriangulation (by decide)])) =
      pentagonRhs1 ζ * pentagonRhs2 ζ * pentagonRhs3 ζ :=
  extendedMoveSeqMatrix_three_eq (by decide) (rhsMoves 5) (pivotMove 4) (pivotMove 2)
    (zeroMove (by decide)) rhsMoves_five_eq pentagonTri1_eq_initialTriangulation
    apply_pentagon_rhs1 apply_pentagon_rhs2 apply_pentagon_rhs3 (Equiv.swap 1 2)
    (pentagonRhs1 ζ) (pentagonRhs2 ζ) (pentagonRhs3 ζ) ζ
    (fun _ _ ↦ extendedPachnerMatrix_pentagonRhs3 ζ)
    (fun _ _ ↦ extendedPachnerMatrix_pentagonRhs2 ζ)
    (fun _ _ ↦ extendedPachnerMatrix_pentagonRhs1 ζ) _ _

end Pentagon

/-! ### 2. Solving the hexagon equation -/

section Hexagon

/-- Explicit $4$-component vector associated to a tetrahedron with parameters `ζ : Fin 4 → F`. -/
def hexagonTetraVec {F : Type*} [Field F] (ζ : Fin 4 → F) : Fin 4 → F :=
  ![1 / ((ζ 0 - ζ 1) * (ζ 0 - ζ 2) * (ζ 0 - ζ 3)), 1 / ((ζ 1 - ζ 0) * (ζ 1 - ζ 2) * (ζ 1 - ζ 3)),
    1 / ((ζ 2 - ζ 0) * (ζ 2 - ζ 1) * (ζ 2 - ζ 3)), 1 / ((ζ 3 - ζ 0) * (ζ 3 - ζ 1) * (ζ 3 - ζ 2))]
theorem hexagonTetraVec_def {F : Type*} [Field F] (ζ : Fin 4 → F) : hexagonTetraVec ζ =
    ![1 / ((ζ 0 - ζ 1) * (ζ 0 - ζ 2) * (ζ 0 - ζ 3)), 1 / ((ζ 1 - ζ 0) * (ζ 1 - ζ 2) * (ζ 1 - ζ 3)),
      1 / ((ζ 2 - ζ 0) * (ζ 2 - ζ 1) * (ζ 2 - ζ 3)),
      1 / ((ζ 3 - ζ 0) * (ζ 3 - ζ 1) * (ζ 3 - ζ 2))] := rfl
@[simp, grind =] theorem hexagonTetraVec_zero {F : Type*} [Field F] (ζ : Fin 4 → F) :
    hexagonTetraVec ζ 0 = 1 / ((ζ 0 - ζ 1) * (ζ 0 - ζ 2) * (ζ 0 - ζ 3)) := rfl
@[simp, grind =] theorem hexagonTetraVec_one {F : Type*} [Field F] (ζ : Fin 4 → F) :
    hexagonTetraVec ζ 1 = 1 / ((ζ 1 - ζ 0) * (ζ 1 - ζ 2) * (ζ 1 - ζ 3)) := rfl
@[simp, grind =] theorem hexagonTetraVec_two {F : Type*} [Field F] (ζ : Fin 4 → F) :
    hexagonTetraVec ζ 2 = 1 / ((ζ 2 - ζ 0) * (ζ 2 - ζ 1) * (ζ 2 - ζ 3)) := rfl
@[simp, grind =] theorem hexagonTetraVec_three {F : Type*} [Field F] (ζ : Fin 4 → F) :
    hexagonTetraVec ζ 3 = 1 / ((ζ 3 - ζ 0) * (ζ 3 - ζ 1) * (ζ 3 - ζ 2)) := rfl

/-- Moment vanishing `∑ i, hexagonTetraVec ζ i * ζ i ^ m = 0` (`m < 3`) for distinct `ζ`. -/
theorem sum_hexagonTetraVec_mul_pow_eq_zero {F : Type*} [Field F] {ζ : Fin 4 → F}
    (hζ : Function.Injective ζ) {m : ℕ} (hm : m < 3) :
    ∑ i : Fin 4, hexagonTetraVec ζ i * ζ i ^ m = 0 := by
  have hs : ∀ i j : Fin 4, i ≠ j → ζ i - ζ j ≠ 0 := fun _ _ h ↦ sub_ne_zero.mpr (hζ.ne h)
  have := hs 0 1 (by decide); have := hs 0 2 (by decide); have := hs 0 3 (by decide)
  have := hs 1 0 (by decide); have := hs 1 2 (by decide); have := hs 1 3 (by decide)
  have := hs 2 0 (by decide); have := hs 2 1 (by decide); have := hs 2 3 (by decide)
  have := hs 3 0 (by decide); have := hs 3 1 (by decide); have := hs 3 2 (by decide)
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;>
    rw [Fin.sum_univ_four, hexagonTetraVec_zero, hexagonTetraVec_one, hexagonTetraVec_two,
      hexagonTetraVec_three] <;> field_simp <;> ring

/-- Bridge between `hexagonTetraVec` and `simplexVector` on any $3$-simplex of `Fin 6`. -/
theorem hexagonTetraVec_eq_simplexVector {F : Type*} [Field F] (ζ : Fin 6 → F)
    (a : Fin 4 ↪o Fin 6) (i : Fin 4) :
    hexagonTetraVec (ζ ∘ a) i =
      simplexVector (Set.powersetCard.ofFinEmbEquiv a) ζ (a i) := by
  let s : Simplex 6 := Set.powersetCard.ofFinEmbEquiv a
  have hs : Set.powersetCard.ofFinEmbEquiv.symm s = a := Equiv.symm_apply_apply _ a
  have h := simplexVector_ofFinEmbEquiv_symm_apply (by decide : 3 ≤ 6) s ζ i
  rw [hs, tupleF_six, moveToFront_succ, tupleG_cons, Fin.prod_univ_three] at h
  change hexagonTetraVec (ζ ∘ a) i = simplexVector s ζ (a i); rw [h]
  fin_cases i <;>
    simp only [hexagonTetraVec_def, Matrix.cons_val_zero', Matrix.cons_val_succ',
      Function.comp_apply, one_div] <;> dsimp [Fin.succAbove]

/-- Explicit $3 \times 2$ matrix associated to the Pachner $2$-$3$ move on `01234`. -/
def pachner23Matrix {F : Type*} [Field F] (ζ : Fin 5 → F) : Matrix (Fin 3) (Fin 2) F :=
  Matrix.of ![![(ζ 0 - ζ 4) / (ζ 0 - ζ 2), (ζ 4 - ζ 2) / (ζ 0 - ζ 2)],
    ![(ζ 0 - ζ 3) / (ζ 0 - ζ 2), (ζ 3 - ζ 2) / (ζ 0 - ζ 2)],
    ![(ζ 0 - ζ 1) / (ζ 0 - ζ 2), (ζ 1 - ζ 2) / (ζ 0 - ζ 2)]]
theorem pachner23Matrix_def {F : Type*} [Field F] (ζ : Fin 5 → F) : pachner23Matrix ζ =
    Matrix.of ![![(ζ 0 - ζ 4) / (ζ 0 - ζ 2), (ζ 4 - ζ 2) / (ζ 0 - ζ 2)],
      ![(ζ 0 - ζ 3) / (ζ 0 - ζ 2), (ζ 3 - ζ 2) / (ζ 0 - ζ 2)],
      ![(ζ 0 - ζ 1) / (ζ 0 - ζ 2), (ζ 1 - ζ 2) / (ζ 0 - ζ 2)]] := rfl

/-- Each row of `pachner23Matrix ζ` sums to `1` when `ζ : Fin 5 → F` is injective. -/
theorem row_sum_pachner23Matrix {F : Type*} [Field F] {ζ : Fin 5 → F}
    (hζ : Function.Injective ζ) (i : Fin 3) : ∑ j : Fin 2, pachner23Matrix ζ i j = 1 := by
  have := sub_ne_zero.mpr (hζ.ne (by decide : (0 : Fin 5) ≠ 2))
  fin_cases i <;>
    simp only [Fin.sum_univ_two, pachner23Matrix_def, Matrix.of_apply,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val] <;> field_simp <;> ring

/-- Input $2 \times 5$ tetrahedron-vector matrix on `01234` (`0134` and `1234`). -/
def hexagonPolyInMatrix {F : Type*} [Field F] (ζ : Fin 5 → F) : Matrix (Fin 2) (Fin 5) F :=
  let f0134 := hexagonTetraVec ![ζ 0, ζ 1, ζ 3, ζ 4]
  let f1234 := hexagonTetraVec ![ζ 1, ζ 2, ζ 3, ζ 4]
  Matrix.of ![![f0134 0, f0134 1, 0, f0134 2, f0134 3], ![0, f1234 0, f1234 1, f1234 2, f1234 3]]
theorem hexagonPolyInMatrix_def {F : Type*} [Field F] (ζ : Fin 5 → F) : hexagonPolyInMatrix ζ =
    let f0134 := hexagonTetraVec ![ζ 0, ζ 1, ζ 3, ζ 4]
    let f1234 := hexagonTetraVec ![ζ 1, ζ 2, ζ 3, ζ 4]
    Matrix.of ![![f0134 0, f0134 1, 0, f0134 2, f0134 3],
      ![0, f1234 0, f1234 1, f1234 2, f1234 3]] := rfl

/-- Output $3 \times 5$ tetrahedron-vector matrix on `01234` (`0123`, `0124`, and `0234`). -/
def hexagonPolyOutMatrix {F : Type*} [Field F] (ζ : Fin 5 → F) : Matrix (Fin 3) (Fin 5) F :=
  let f0123 := hexagonTetraVec ![ζ 0, ζ 1, ζ 2, ζ 3]
  let f0124 := hexagonTetraVec ![ζ 0, ζ 1, ζ 2, ζ 4]
  let f0234 := hexagonTetraVec ![ζ 0, ζ 2, ζ 3, ζ 4]
  Matrix.of ![![f0123 0, f0123 1, f0123 2, f0123 3, 0],
    ![f0124 0, f0124 1, f0124 2, 0, f0124 3], ![f0234 0, 0, f0234 1, f0234 2, f0234 3]]
theorem hexagonPolyOutMatrix_def {F : Type*} [Field F] (ζ : Fin 5 → F) : hexagonPolyOutMatrix ζ =
    let f0123 := hexagonTetraVec ![ζ 0, ζ 1, ζ 2, ζ 3]
    let f0124 := hexagonTetraVec ![ζ 0, ζ 1, ζ 2, ζ 4]
    let f0234 := hexagonTetraVec ![ζ 0, ζ 2, ζ 3, ζ 4]
    Matrix.of ![![f0123 0, f0123 1, f0123 2, f0123 3, 0],
      ![f0124 0, f0124 1, f0124 2, 0, f0124 3], ![f0234 0, 0, f0234 1, f0234 2, f0234 3]] := rfl

/-- Explicit $3 \times 5$ local Pachner $2$-$3$ matrix-vector relation (`0134, 1234 → 0123, 0124,
0234`). -/
theorem pachner23Matrix_mul_hexagonPolyInMatrix {F : Type*} [Field F] {ζ : Fin 5 → F}
    (hζ : Function.Injective ζ) :
    pachner23Matrix ζ * hexagonPolyInMatrix ζ = hexagonPolyOutMatrix ζ := by
  have hs : ∀ i j : Fin 5, i ≠ j → ζ i - ζ j ≠ 0 := fun _ _ h ↦ sub_ne_zero.mpr (hζ.ne h)
  have := hs 0 1 (by decide); have := hs 0 2 (by decide); have := hs 0 3 (by decide)
  have := hs 0 4 (by decide); have := hs 1 0 (by decide); have := hs 1 2 (by decide)
  have := hs 1 3 (by decide); have := hs 1 4 (by decide); have := hs 2 0 (by decide)
  have := hs 2 1 (by decide); have := hs 2 3 (by decide); have := hs 2 4 (by decide)
  have := hs 3 0 (by decide); have := hs 3 1 (by decide); have := hs 3 2 (by decide)
  have := hs 3 4 (by decide); have := hs 4 0 (by decide); have := hs 4 1 (by decide)
  have := hs 4 2 (by decide); have := hs 4 3 (by decide)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, pachner23Matrix_def, hexagonPolyInMatrix_def,
      hexagonPolyOutMatrix_def, hexagonTetraVec_def, Matrix.of_apply, Matrix.cons_val_zero',
      Matrix.cons_val_succ', Matrix.cons_val, mul_zero, add_zero, zero_add] <;>
    field_simp <;> ring

/-- Bundled Pachner $2$-$3$ move at `n = 6, q = 5` (`beforeVerts = {0, 2}`,
`afterVerts = {1, 3, 4}`). -/
def hexagonPachner23Move : PachnerMove 6 :=
  mkPachnerMove (5 : Fin 6) (Set.powersetCard.ofCard (s := {0, 2}) (by decide))
    (by change (5 : Fin 6) ∉ ({0, 2} : Finset (Fin 6)); decide)
theorem hexagonPachner23Move_def : hexagonPachner23Move =
    mkPachnerMove (5 : Fin 6) (Set.powersetCard.ofCard (s := {0, 2}) (by decide))
      (by change (5 : Fin 6) ∉ ({0, 2} : Finset (Fin 6)); decide) := rfl

/-- Bridge from `pachnerMatrix` at `n = 6, q = 5` (`hexagonPachner23Move`) to `pachner23Matrix`. -/
theorem pachnerMatrix_hexagonPachner23Move_eq_pachner23Matrix {F : Type*} [Field F]
    (ζ : Fin 6 → F) :
    pachnerMatrix hexagonPachner23Move ζ = pachner23Matrix (ζ ∘ Fin.castSucc) := by
  ext i j
  rw [pachnerMatrix_two_before_eq hexagonPachner23Move rfl 0 2 (by decide) (by decide)
    ![1, 3, 4] (by decide) (by decide) ζ i j]
  fin_cases i <;> fin_cases j <;> rfl

/-- Constructor for a $3$-simplex on `Fin 6` from an explicit $4$-element vertex finset. -/
def hexagonSimplex (s : Finset (Fin 6)) (hs : s.card = 4 := by decide) : Simplex 6 :=
  Set.powersetCard.ofCard hs
theorem hexagonSimplex_def (s : Finset (Fin 6)) (hs : s.card = 4) :
    hexagonSimplex s hs = Set.powersetCard.ofCard hs := rfl
@[simp, grind =] theorem coe_hexagonSimplex (s : Finset (Fin 6)) (hs : s.card = 4) :
    (hexagonSimplex s hs : Finset (Fin 6)) = s := rfl

/-- Shifted-octahedron triangulation `(1)`: `{0123, 0134, 0145}`. -/
def hexagonTri1 : Finset (Simplex 6) :=
  {hexagonSimplex {0, 1, 2, 3}, hexagonSimplex {0, 1, 3, 4}, hexagonSimplex {0, 1, 4, 5}}
/-- Shifted-octahedron triangulation `(2)`: `{0123, 0135, 0345, 1345}`. -/
def hexagonTri2 : Finset (Simplex 6) :=
  {hexagonSimplex {0, 1, 2, 3}, hexagonSimplex {0, 1, 3, 5},
   hexagonSimplex {0, 3, 4, 5}, hexagonSimplex {1, 3, 4, 5}}
/-- Shifted-octahedron triangulation `(3)`: `{0124, 0145, 0234, 1234}`. -/
def hexagonTri3 : Finset (Simplex 6) :=
  {hexagonSimplex {0, 1, 2, 4}, hexagonSimplex {0, 1, 4, 5},
   hexagonSimplex {0, 2, 3, 4}, hexagonSimplex {1, 2, 3, 4}}
/-- Shifted-octahedron triangulation `(4)`: `{0125, 0235, 0345, 1235, 1345}`. -/
def hexagonTri4 : Finset (Simplex 6) :=
  {hexagonSimplex {0, 1, 2, 5}, hexagonSimplex {0, 2, 3, 5}, hexagonSimplex {0, 3, 4, 5},
   hexagonSimplex {1, 2, 3, 5}, hexagonSimplex {1, 3, 4, 5}}
/-- Shifted-octahedron triangulation `(5)`: `{0125, 0234, 0245, 1234, 1245}`. -/
def hexagonTri5 : Finset (Simplex 6) :=
  {hexagonSimplex {0, 1, 2, 5}, hexagonSimplex {0, 2, 3, 4}, hexagonSimplex {0, 2, 4, 5},
   hexagonSimplex {1, 2, 3, 4}, hexagonSimplex {1, 2, 4, 5}}
/-- Shifted-octahedron triangulation `(6)`: `{0125, 0235, 0345, 1234, 1245, 2345}`. -/
def hexagonTri6 : Finset (Simplex 6) :=
  {hexagonSimplex {0, 1, 2, 5}, hexagonSimplex {0, 2, 3, 5}, hexagonSimplex {0, 3, 4, 5},
   hexagonSimplex {1, 2, 3, 4}, hexagonSimplex {1, 2, 4, 5}, hexagonSimplex {2, 3, 4, 5}}
/-- Triangulation `(1)` coincides with `initialTriangulation 6`. -/
theorem hexagonTri1_eq_initialTriangulation : hexagonTri1 = initialTriangulation 6 := by decide
/-- Triangulation `(6)` coincides with `finalTriangulation 6`. -/
theorem hexagonTri6_eq_finalTriangulation : hexagonTri6 = finalTriangulation 6 := by decide
/-- Explicit move list `lhsMoves 6 = [pivotMove 2, pivotMove 4, zeroMove _]`. -/
theorem lhsMoves_six_eq : lhsMoves 6 = [pivotMove 2, pivotMove 4, zeroMove (by decide)] := rfl
/-- Explicit move list `rhsMoves 6 = [pivotMove 5, pivotMove 3, pivotMove 1]`. -/
theorem rhsMoves_six_eq : rhsMoves 6 = [pivotMove 5, pivotMove 3, pivotMove 1] := rfl
/-- First hexagon LHS move `(1) → (2)` via `pivotMove 2`. -/
theorem apply_hexagon_lhs1 : (pivotMove (2 : Fin 6)).apply (by decide) hexagonTri1 = hexagonTri2 :=
  by decide
/-- Second hexagon LHS move `(2) → (4)` via `pivotMove 4`. -/
theorem apply_hexagon_lhs2 : (pivotMove (4 : Fin 6)).apply (by decide) hexagonTri2 = hexagonTri4 :=
  by decide
/-- Third hexagon LHS move `(4) → (6)` via `zeroMove`. -/
theorem apply_hexagon_lhs3 :
    (zeroMove (by decide : 1 ≤ 6)).apply (by decide) hexagonTri4 = hexagonTri6 := by decide
/-- First hexagon RHS move `(1) → (3)` via `pivotMove 5`. -/
theorem apply_hexagon_rhs1 : (pivotMove (5 : Fin 6)).apply (by decide) hexagonTri1 = hexagonTri3 :=
  by decide
/-- Second hexagon RHS move `(3) → (5)` via `pivotMove 3`. -/
theorem apply_hexagon_rhs2 : (pivotMove (3 : Fin 6)).apply (by decide) hexagonTri3 = hexagonTri5 :=
  by decide
/-- Third hexagon RHS move `(5) → (6)` via `pivotMove 1`. -/
theorem apply_hexagon_rhs3 : (pivotMove (1 : Fin 6)).apply (by decide) hexagonTri5 = hexagonTri6 :=
  by decide
/-- First (leftmost) $6 \times 5$ matrix on the hexagon LHS, extending `(4) → (6)`. -/
def hexagonLhs1 {F : Type*} [Field F] (ζ : Fin 6 → F) : Matrix (Fin 6) (Fin 5) F :=
  Matrix.of ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0],
    ![0, 0, 0, (ζ 2 - ζ 5) / (ζ 2 - ζ 4), (ζ 5 - ζ 4) / (ζ 2 - ζ 4)],
    ![0, 0, 0, (ζ 2 - ζ 3) / (ζ 2 - ζ 4), (ζ 3 - ζ 4) / (ζ 2 - ζ 4)],
    ![0, 0, 0, (ζ 2 - ζ 1) / (ζ 2 - ζ 4), (ζ 1 - ζ 4) / (ζ 2 - ζ 4)]]
theorem hexagonLhs1_def {F : Type*} [Field F] (ζ : Fin 6 → F) : hexagonLhs1 ζ =
    Matrix.of ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0],
      ![0, 0, 0, (ζ 2 - ζ 5) / (ζ 2 - ζ 4), (ζ 5 - ζ 4) / (ζ 2 - ζ 4)],
      ![0, 0, 0, (ζ 2 - ζ 3) / (ζ 2 - ζ 4), (ζ 3 - ζ 4) / (ζ 2 - ζ 4)],
      ![0, 0, 0, (ζ 2 - ζ 1) / (ζ 2 - ζ 4), (ζ 1 - ζ 4) / (ζ 2 - ζ 4)]] := rfl

/-- Second (middle) $5 \times 4$ matrix on the hexagon LHS, extending `(2) → (4)`. -/
def hexagonLhs2 {F : Type*} [Field F] (ζ : Fin 6 → F) : Matrix (Fin 5) (Fin 4) F :=
  Matrix.of ![![(ζ 2 - ζ 3) / (ζ 2 - ζ 5), (ζ 3 - ζ 5) / (ζ 2 - ζ 5), 0, 0],
    ![(ζ 2 - ζ 1) / (ζ 2 - ζ 5), (ζ 1 - ζ 5) / (ζ 2 - ζ 5), 0, 0], ![0, 0, 1, 0],
    ![(ζ 2 - ζ 0) / (ζ 2 - ζ 5), (ζ 0 - ζ 5) / (ζ 2 - ζ 5), 0, 0], ![0, 0, 0, 1]]
theorem hexagonLhs2_def {F : Type*} [Field F] (ζ : Fin 6 → F) : hexagonLhs2 ζ =
    Matrix.of ![![(ζ 2 - ζ 3) / (ζ 2 - ζ 5), (ζ 3 - ζ 5) / (ζ 2 - ζ 5), 0, 0],
      ![(ζ 2 - ζ 1) / (ζ 2 - ζ 5), (ζ 1 - ζ 5) / (ζ 2 - ζ 5), 0, 0], ![0, 0, 1, 0],
      ![(ζ 2 - ζ 0) / (ζ 2 - ζ 5), (ζ 0 - ζ 5) / (ζ 2 - ζ 5), 0, 0], ![0, 0, 0, 1]] := rfl
/-- Third (rightmost) $4 \times 3$ matrix on the hexagon LHS, extending `(1) → (2)`. -/
def hexagonLhs3 {F : Type*} [Field F] (ζ : Fin 6 → F) : Matrix (Fin 4) (Fin 3) F :=
  Matrix.of ![![1, 0, 0], ![0, (ζ 3 - ζ 4) / (ζ 3 - ζ 5), (ζ 4 - ζ 5) / (ζ 3 - ζ 5)],
    ![0, (ζ 3 - ζ 1) / (ζ 3 - ζ 5), (ζ 1 - ζ 5) / (ζ 3 - ζ 5)],
    ![0, (ζ 3 - ζ 0) / (ζ 3 - ζ 5), (ζ 0 - ζ 5) / (ζ 3 - ζ 5)]]
theorem hexagonLhs3_def {F : Type*} [Field F] (ζ : Fin 6 → F) : hexagonLhs3 ζ =
    Matrix.of ![![1, 0, 0], ![0, (ζ 3 - ζ 4) / (ζ 3 - ζ 5), (ζ 4 - ζ 5) / (ζ 3 - ζ 5)],
      ![0, (ζ 3 - ζ 1) / (ζ 3 - ζ 5), (ζ 1 - ζ 5) / (ζ 3 - ζ 5)],
      ![0, (ζ 3 - ζ 0) / (ζ 3 - ζ 5), (ζ 0 - ζ 5) / (ζ 3 - ζ 5)]] := rfl
/-- First (leftmost) $6 \times 5$ matrix on the hexagon RHS, extending `(5) → (6)`. -/
def hexagonRhs1 {F : Type*} [Field F] (ζ : Fin 6 → F) : Matrix (Fin 6) (Fin 5) F :=
  Matrix.of ![![1, 0, 0, 0, 0],
    ![0, (ζ 3 - ζ 4) / (ζ 3 - ζ 5), (ζ 4 - ζ 5) / (ζ 3 - ζ 5), 0, 0],
    ![0, (ζ 3 - ζ 2) / (ζ 3 - ζ 5), (ζ 2 - ζ 5) / (ζ 3 - ζ 5), 0, 0],
    ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1],
    ![0, (ζ 3 - ζ 0) / (ζ 3 - ζ 5), (ζ 0 - ζ 5) / (ζ 3 - ζ 5), 0, 0]]
theorem hexagonRhs1_def {F : Type*} [Field F] (ζ : Fin 6 → F) : hexagonRhs1 ζ =
    Matrix.of ![![1, 0, 0, 0, 0],
      ![0, (ζ 3 - ζ 4) / (ζ 3 - ζ 5), (ζ 4 - ζ 5) / (ζ 3 - ζ 5), 0, 0],
      ![0, (ζ 3 - ζ 2) / (ζ 3 - ζ 5), (ζ 2 - ζ 5) / (ζ 3 - ζ 5), 0, 0],
      ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1],
      ![0, (ζ 3 - ζ 0) / (ζ 3 - ζ 5), (ζ 0 - ζ 5) / (ζ 3 - ζ 5), 0, 0]] := rfl
/-- Second (middle) $5 \times 4$ matrix on the hexagon RHS, extending `(3) → (5)`. -/
def hexagonRhs2 {F : Type*} [Field F] (ζ : Fin 6 → F) : Matrix (Fin 5) (Fin 4) F :=
  Matrix.of ![![(ζ 2 - ζ 4) / (ζ 2 - ζ 5), (ζ 4 - ζ 5) / (ζ 2 - ζ 5), 0, 0], ![0, 0, 1, 0],
    ![(ζ 2 - ζ 1) / (ζ 2 - ζ 5), (ζ 1 - ζ 5) / (ζ 2 - ζ 5), 0, 0], ![0, 0, 0, 1],
    ![(ζ 2 - ζ 0) / (ζ 2 - ζ 5), (ζ 0 - ζ 5) / (ζ 2 - ζ 5), 0, 0]]
theorem hexagonRhs2_def {F : Type*} [Field F] (ζ : Fin 6 → F) : hexagonRhs2 ζ =
    Matrix.of ![![(ζ 2 - ζ 4) / (ζ 2 - ζ 5), (ζ 4 - ζ 5) / (ζ 2 - ζ 5), 0, 0], ![0, 0, 1, 0],
      ![(ζ 2 - ζ 1) / (ζ 2 - ζ 5), (ζ 1 - ζ 5) / (ζ 2 - ζ 5), 0, 0], ![0, 0, 0, 1],
      ![(ζ 2 - ζ 0) / (ζ 2 - ζ 5), (ζ 0 - ζ 5) / (ζ 2 - ζ 5), 0, 0]] := rfl
/-- Third (rightmost) $4 \times 3$ matrix on the hexagon RHS, extending `(1) → (3)`. -/
def hexagonRhs3 {F : Type*} [Field F] (ζ : Fin 6 → F) : Matrix (Fin 4) (Fin 3) F :=
  Matrix.of ![![(ζ 2 - ζ 3) / (ζ 2 - ζ 4), (ζ 3 - ζ 4) / (ζ 2 - ζ 4), 0], ![0, 0, 1],
    ![(ζ 2 - ζ 1) / (ζ 2 - ζ 4), (ζ 1 - ζ 4) / (ζ 2 - ζ 4), 0],
    ![(ζ 2 - ζ 0) / (ζ 2 - ζ 4), (ζ 0 - ζ 4) / (ζ 2 - ζ 4), 0]]
theorem hexagonRhs3_def {F : Type*} [Field F] (ζ : Fin 6 → F) : hexagonRhs3 ζ =
    Matrix.of ![![(ζ 2 - ζ 3) / (ζ 2 - ζ 4), (ζ 3 - ζ 4) / (ζ 2 - ζ 4), 0], ![0, 0, 1],
      ![(ζ 2 - ζ 1) / (ζ 2 - ζ 4), (ζ 1 - ζ 4) / (ζ 2 - ζ 4), 0],
      ![(ζ 2 - ζ 0) / (ζ 2 - ζ 4), (ζ 0 - ζ 4) / (ζ 2 - ζ 4), 0]] := rfl

/-- **Hexagon equation**: over any field `F` and for all injective `ζ : Fin 6 → F`,
`hexagonLhs1 ζ * hexagonLhs2 ζ * hexagonLhs3 ζ = hexagonRhs1 ζ * hexagonRhs2 ζ * hexagonRhs3 ζ`. -/
theorem hexagon_lhs_mul_eq_rhs {F : Type*} [Field F] {ζ : Fin 6 → F}
    (hζ : Function.Injective ζ) :
    hexagonLhs1 ζ * hexagonLhs2 ζ * hexagonLhs3 ζ =
      hexagonRhs1 ζ * hexagonRhs2 ζ * hexagonRhs3 ζ := by
  have := sub_ne_zero.mpr (hζ.ne (by decide : (2 : Fin 6) ≠ 4))
  have := sub_ne_zero.mpr (hζ.ne (by decide : (2 : Fin 6) ≠ 5))
  have := sub_ne_zero.mpr (hζ.ne (by decide : (3 : Fin 6) ≠ 5))
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_five, Fin.sum_univ_four, hexagonLhs1_def,
      hexagonLhs2_def, hexagonLhs3_def, hexagonRhs1_def, hexagonRhs2_def, hexagonRhs3_def,
      Matrix.of_apply, Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val,
      zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add] <;> field_simp <;> ring

private def hexagonVec1 : Fin 3 → Simplex 6 :=
  ![hexagonSimplex {0, 1, 2, 3}, hexagonSimplex {0, 1, 3, 4}, hexagonSimplex {0, 1, 4, 5}]
private def hexagonVec2 : Fin 4 → Simplex 6 :=
  ![hexagonSimplex {0, 1, 2, 3}, hexagonSimplex {0, 1, 3, 5},
    hexagonSimplex {0, 3, 4, 5}, hexagonSimplex {1, 3, 4, 5}]
private def hexagonVec3 : Fin 4 → Simplex 6 :=
  ![hexagonSimplex {0, 1, 2, 4}, hexagonSimplex {0, 1, 4, 5},
    hexagonSimplex {0, 2, 3, 4}, hexagonSimplex {1, 2, 3, 4}]
private def hexagonVec4 : Fin 5 → Simplex 6 :=
  ![hexagonSimplex {0, 1, 2, 5}, hexagonSimplex {0, 2, 3, 5}, hexagonSimplex {0, 3, 4, 5},
    hexagonSimplex {1, 2, 3, 5}, hexagonSimplex {1, 3, 4, 5}]
private def hexagonVec5 : Fin 5 → Simplex 6 :=
  ![hexagonSimplex {0, 1, 2, 5}, hexagonSimplex {0, 2, 3, 4}, hexagonSimplex {0, 2, 4, 5},
    hexagonSimplex {1, 2, 3, 4}, hexagonSimplex {1, 2, 4, 5}]
private def hexagonVec6 : Fin 6 → Simplex 6 :=
  ![hexagonSimplex {0, 1, 2, 5}, hexagonSimplex {0, 2, 3, 5}, hexagonSimplex {0, 3, 4, 5},
    hexagonSimplex {1, 2, 3, 4}, hexagonSimplex {1, 2, 4, 5}, hexagonSimplex {2, 3, 4, 5}]

/-- `hexagonLhs1 ζ` coincides with `extendedPachnerMatrix` for `zeroMove` on `hexagonTri4`. -/
theorem extendedPachnerMatrix_hexagonLhs1 {F : Type*} [Field F] (ζ : Fin 6 → F) :
    (extendedPachnerMatrix (by decide) (zeroMove (by decide : 1 ≤ 6)) hexagonTri4 ζ).submatrix
      (finCongr (by rw [apply_hexagon_lhs3]; decide)) (finCongr (by decide)) = hexagonLhs1 ζ :=
  eval_ext_two_before (by decide) rfl _ _ _ apply_hexagon_lhs3 hexagonVec6
    ![![0, 1, 2, 5], ![0, 2, 3, 5], ![0, 3, 4, 5], ![1, 2, 3, 4], ![1, 2, 4, 5], ![2, 3, 4, 5]]
    hexagonVec4 ![![0, 1, 2, 5], ![0, 2, 3, 5], ![0, 3, 4, 5], ![1, 2, 3, 5], ![1, 3, 4, 5]]
    (Equiv.refl _) (Equiv.refl _) 2 4 ![1, 3, 5] _ (by rw [apply_hexagon_lhs3]; decide)
    (by decide) ζ fun r c ↦ by
      fin_cases r <;> fin_cases c <;>
        simp only [Equiv.refl_apply, hexagonVec6, hexagonVec4, hexagonLhs1_def, Matrix.of_apply,
          Matrix.cons_val_zero', Matrix.cons_val_succ', coe_hexagonSimplex, zeroMove_q] <;>
        simp [Fin.sum_univ_three, Finset.insert_subset_iff]
/-- `hexagonLhs2 ζ` coincides with `extendedPachnerMatrix` for `pivotMove 4` on `hexagonTri2`. -/
theorem extendedPachnerMatrix_hexagonLhs2 {F : Type*} [Field F] (ζ : Fin 6 → F) :
    (extendedPachnerMatrix (by decide) (pivotMove (4 : Fin 6)) hexagonTri2 ζ).submatrix
      (finCongr (by rw [apply_hexagon_lhs2]; decide)) (finCongr (by decide)) = hexagonLhs2 ζ :=
  eval_ext_two_before (by decide) rfl _ _ _ apply_hexagon_lhs2 hexagonVec4
    ![![0, 1, 2, 5], ![0, 2, 3, 5], ![0, 3, 4, 5], ![1, 2, 3, 5], ![1, 3, 4, 5]]
    hexagonVec2 ![![0, 1, 2, 3], ![0, 1, 3, 5], ![0, 3, 4, 5], ![1, 3, 4, 5]]
    (Equiv.refl _) (Equiv.refl _) 2 5 ![0, 1, 3] _ (by rw [apply_hexagon_lhs2]; decide)
    (by decide) ζ fun r c ↦ by
      fin_cases r <;> fin_cases c <;>
        simp only [Equiv.refl_apply, hexagonVec4, hexagonVec2, hexagonLhs2_def, Matrix.of_apply,
          Matrix.cons_val_zero', Matrix.cons_val_succ', coe_hexagonSimplex, pivotMove_q] <;>
        simp [Fin.sum_univ_three, Finset.insert_subset_iff]
/-- `hexagonLhs3 ζ` coincides with `extendedPachnerMatrix` for `pivotMove 2` on `hexagonTri1`. -/
theorem extendedPachnerMatrix_hexagonLhs3 {F : Type*} [Field F] (ζ : Fin 6 → F) :
    (extendedPachnerMatrix (by decide) (pivotMove (2 : Fin 6)) hexagonTri1 ζ).submatrix
      (finCongr (by rw [apply_hexagon_lhs1]; decide)) (finCongr (by decide)) = hexagonLhs3 ζ :=
  eval_ext_two_before (by decide) rfl _ _ _ apply_hexagon_lhs1 hexagonVec2
    ![![0, 1, 2, 3], ![0, 1, 3, 5], ![0, 3, 4, 5], ![1, 3, 4, 5]]
    hexagonVec1 ![![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 1, 4, 5]]
    (Equiv.refl _) (Equiv.refl _) 3 5 ![0, 1, 4] _ (by rw [apply_hexagon_lhs1]; decide)
    (by decide) ζ fun r c ↦ by
      fin_cases r <;> fin_cases c <;>
        simp only [Equiv.refl_apply, hexagonVec2, hexagonVec1, hexagonLhs3_def, Matrix.of_apply,
          Matrix.cons_val_zero', Matrix.cons_val_succ', coe_hexagonSimplex, pivotMove_q] <;>
        simp [Fin.sum_univ_three]
/-- `hexagonRhs1 ζ` coincides with `extendedPachnerMatrix` for `pivotMove 1` on `hexagonTri5`. -/
theorem extendedPachnerMatrix_hexagonRhs1 {F : Type*} [Field F] (ζ : Fin 6 → F) :
    (extendedPachnerMatrix (by decide) (pivotMove (1 : Fin 6)) hexagonTri5 ζ).submatrix
      (finCongr (by rw [apply_hexagon_rhs3]; decide)) (finCongr (by decide)) = hexagonRhs1 ζ :=
  eval_ext_two_before (by decide) rfl _ _ _ apply_hexagon_rhs3 hexagonVec6
    ![![0, 1, 2, 5], ![0, 2, 3, 5], ![0, 3, 4, 5], ![1, 2, 3, 4], ![1, 2, 4, 5], ![2, 3, 4, 5]]
    hexagonVec5 ![![0, 1, 2, 5], ![0, 2, 3, 4], ![0, 2, 4, 5], ![1, 2, 3, 4], ![1, 2, 4, 5]]
    (Equiv.refl _) (Equiv.refl _) 3 5 ![0, 2, 4] _ (by rw [apply_hexagon_rhs3]; decide)
    (by decide) ζ fun r c ↦ by
      fin_cases r <;> fin_cases c <;>
        simp only [Equiv.refl_apply, hexagonVec6, hexagonVec5, hexagonRhs1_def, Matrix.of_apply,
          Matrix.cons_val_zero', Matrix.cons_val_succ', coe_hexagonSimplex, pivotMove_q] <;>
        simp [Fin.sum_univ_three, Finset.insert_subset_iff]
/-- `hexagonRhs2 ζ` coincides with `extendedPachnerMatrix` for `pivotMove 3` on `hexagonTri3`. -/
theorem extendedPachnerMatrix_hexagonRhs2 {F : Type*} [Field F] (ζ : Fin 6 → F) :
    (extendedPachnerMatrix (by decide) (pivotMove (3 : Fin 6)) hexagonTri3 ζ).submatrix
      (finCongr (by rw [apply_hexagon_rhs2]; decide)) (finCongr (by decide)) = hexagonRhs2 ζ :=
  eval_ext_two_before (by decide) rfl _ _ _ apply_hexagon_rhs2 hexagonVec5
    ![![0, 1, 2, 5], ![0, 2, 3, 4], ![0, 2, 4, 5], ![1, 2, 3, 4], ![1, 2, 4, 5]]
    hexagonVec3 ![![0, 1, 2, 4], ![0, 1, 4, 5], ![0, 2, 3, 4], ![1, 2, 3, 4]]
    (Equiv.refl _) (Equiv.refl _) 2 5 ![0, 1, 4] _ (by rw [apply_hexagon_rhs2]; decide)
    (by decide) ζ fun r c ↦ by
      fin_cases r <;> fin_cases c <;>
        simp only [Equiv.refl_apply, hexagonVec5, hexagonVec3, hexagonRhs2_def, Matrix.of_apply,
          Matrix.cons_val_zero', Matrix.cons_val_succ', coe_hexagonSimplex, pivotMove_q] <;>
        simp [Fin.sum_univ_three, Finset.insert_subset_iff]
/-- `hexagonRhs3 ζ` coincides with `extendedPachnerMatrix` for `pivotMove 5` on `hexagonTri1`. -/
theorem extendedPachnerMatrix_hexagonRhs3 {F : Type*} [Field F] (ζ : Fin 6 → F) :
    (extendedPachnerMatrix (by decide) (pivotMove (5 : Fin 6)) hexagonTri1 ζ).submatrix
      (finCongr (by rw [apply_hexagon_rhs1]; decide)) (finCongr (by decide)) = hexagonRhs3 ζ :=
  eval_ext_two_before (by decide) rfl _ _ _ apply_hexagon_rhs1 hexagonVec3
    ![![0, 1, 2, 4], ![0, 1, 4, 5], ![0, 2, 3, 4], ![1, 2, 3, 4]]
    hexagonVec1 ![![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 1, 4, 5]]
    (Equiv.refl _) (Equiv.refl _) 2 4 ![0, 1, 3] _ (by rw [apply_hexagon_rhs1]; decide)
    (by decide) ζ fun r c ↦ by
      fin_cases r <;> fin_cases c <;>
        simp only [Equiv.refl_apply, hexagonVec3, hexagonVec1, hexagonRhs3_def, Matrix.of_apply,
          Matrix.cons_val_zero', Matrix.cons_val_succ', coe_hexagonSimplex, pivotMove_q] <;>
        simp [Fin.sum_univ_three]

/-- `extendedMoveSeqMatrix` along `lhsMoves 6` from `initialTriangulation 6` equals
`hexagonLhs1 ζ * hexagonLhs2 ζ * hexagonLhs3 ζ`. -/
theorem extendedMoveSeqMatrix_lhsMoves_six {F : Type*} [Field F] (ζ : Fin 6 → F) :
    (extendedMoveSeqMatrix (by decide : 2 ≤ 6) (lhsMoves 6) (initialTriangulation 6) ζ).submatrix
      (finCongr (by rw [applyMoves_lhsMoves (by decide), card_finalTriangulation (by decide)]))
      (finCongr (by rw [card_initialTriangulation (by decide)])) =
      hexagonLhs1 ζ * hexagonLhs2 ζ * hexagonLhs3 ζ :=
  extendedMoveSeqMatrix_three_eq (by decide) (lhsMoves 6) (pivotMove 2) (pivotMove 4)
    (zeroMove (by decide)) lhsMoves_six_eq hexagonTri1_eq_initialTriangulation
    apply_hexagon_lhs1 apply_hexagon_lhs2 apply_hexagon_lhs3 (Equiv.refl _)
    (hexagonLhs1 ζ) (hexagonLhs2 ζ) (hexagonLhs3 ζ) ζ
    (fun _ _ ↦ extendedPachnerMatrix_hexagonLhs3 ζ)
    (fun _ _ ↦ extendedPachnerMatrix_hexagonLhs2 ζ)
    (fun _ _ ↦ extendedPachnerMatrix_hexagonLhs1 ζ) _ _

/-- `extendedMoveSeqMatrix` along `rhsMoves 6` from `initialTriangulation 6` equals
`hexagonRhs1 ζ * hexagonRhs2 ζ * hexagonRhs3 ζ`. -/
theorem extendedMoveSeqMatrix_rhsMoves_six {F : Type*} [Field F] (ζ : Fin 6 → F) :
    (extendedMoveSeqMatrix (by decide : 2 ≤ 6) (rhsMoves 6) (initialTriangulation 6) ζ).submatrix
      (finCongr (by rw [applyMoves_rhsMoves (by decide), card_finalTriangulation (by decide)]))
      (finCongr (by rw [card_initialTriangulation (by decide)])) =
      hexagonRhs1 ζ * hexagonRhs2 ζ * hexagonRhs3 ζ :=
  extendedMoveSeqMatrix_three_eq (by decide) (rhsMoves 6) (pivotMove 5) (pivotMove 3)
    (pivotMove 1) rhsMoves_six_eq hexagonTri1_eq_initialTriangulation
    apply_hexagon_rhs1 apply_hexagon_rhs2 apply_hexagon_rhs3 (Equiv.refl _)
    (hexagonRhs1 ζ) (hexagonRhs2 ζ) (hexagonRhs3 ζ) ζ
    (fun _ _ ↦ extendedPachnerMatrix_hexagonRhs3 ζ)
    (fun _ _ ↦ extendedPachnerMatrix_hexagonRhs2 ζ)
    (fun _ _ ↦ extendedPachnerMatrix_hexagonRhs1 ζ) _ _

end Hexagon

/-! ### 3. Solving the heptagon equation -/

section Heptagon

/-- Explicit rational function `f(i, j, k, l, m)` associated to vertex `i` of a $4$-simplex
`{i, j, k, l, m}` with vertex parameters `ζ : Fin n → F`. -/
def heptagonFourSimplexF {n : ℕ} {F : Type*} [Field F] (ζ : Fin n → F)
    (i j k l m : Fin n) : F :=
  (4 * ζ i - ζ j - ζ k - ζ l - ζ m) /
    ((ζ i - ζ j) * (ζ i - ζ k) * (ζ i - ζ l) * (ζ i - ζ m))
theorem heptagonFourSimplexF_def {n : ℕ} {F : Type*} [Field F] (ζ : Fin n → F)
    (i j k l m : Fin n) : heptagonFourSimplexF ζ i j k l m =
      (4 * ζ i - ζ j - ζ k - ζ l - ζ m) /
        ((ζ i - ζ j) * (ζ i - ζ k) * (ζ i - ζ l) * (ζ i - ζ m)) := rfl

private lemma four_div_prod_eq_sum_inv {F : Type*} [Field F] {zi zj zk zl zm : F}
    (hj : zi ≠ zj) (hk : zi ≠ zk) (hl : zi ≠ zl) (hm : zi ≠ zm) :
    (4 * zi - zj - zk - zl - zm) / ((zi - zj) * (zi - zk) * (zi - zl) * (zi - zm)) =
      ((zi - zk) * (zi - zl) * (zi - zm))⁻¹ + ((zi - zj) * (zi - zl) * (zi - zm))⁻¹ +
      ((zi - zj) * (zi - zk) * (zi - zm))⁻¹ + ((zi - zj) * (zi - zk) * (zi - zl))⁻¹ := by
  have := sub_ne_zero.mpr hj; have := sub_ne_zero.mpr hk
  have := sub_ne_zero.mpr hl; have := sub_ne_zero.mpr hm
  field_simp; ring

/-- Bridge from `heptagonFourSimplexF` to `tupleF` at `n = 7` when `ζ i` is distinct from
`ζ j, ζ k, ζ l, ζ m`. -/
theorem heptagonFourSimplexF_eq_tupleF {F : Type*} [Field F] {ζ : Fin 7 → F}
    {i j k l m : Fin 7} (h : Function.Injective (ζ ∘ ![i, j, k, l, m])) :
    heptagonFourSimplexF ζ i j k l m = tupleF ζ ![i, j, k, l, m] := by
  have hj : ζ i ≠ ζ j := h.ne (show (0 : Fin 5) ≠ 1 by decide)
  have hk : ζ i ≠ ζ k := h.ne (show (0 : Fin 5) ≠ 2 by decide)
  have hl : ζ i ≠ ζ l := h.ne (show (0 : Fin 5) ≠ 3 by decide)
  have hm : ζ i ≠ ζ m := h.ne (show (0 : Fin 5) ≠ 4 by decide)
  rw [heptagonFourSimplexF_def, four_div_prod_eq_sum_inv hj hk hl hm, tupleF_seven,
    Fin.sum_univ_four]
  simp only [tupleG_def, Fin.prod_univ_three, Function.comp_apply]
  dsimp [Fin.succAbove]

/-- Partial-fraction expansion of `heptagonFourSimplexF` over erasing one vertex from
`{j, k, l, m}`. -/
theorem heptagonFourSimplexF_eq_sum_erase {n : ℕ} {F : Type*} [Field F] {ζ : Fin n → F}
    (hζ : Function.Injective ζ) {i j k l m : Fin n}
    (hidx : Function.Injective ![i, j, k, l, m]) :
    heptagonFourSimplexF ζ i j k l m =
      ∑ u ∈ ({j, k, l, m} : Finset (Fin n)),
        1 / ∏ v ∈ ({j, k, l, m} : Finset (Fin n)).erase u, (ζ i - ζ v) := by
  have hne : ∀ a b : Fin 5, a ≠ b → ![i, j, k, l, m] a ≠ ![i, j, k, l, m] b :=
    fun _ _ hab ↦ hidx.ne hab
  have hjk : j ≠ k := hne 1 2 (by decide); have hjl : j ≠ l := hne 1 3 (by decide)
  have hjm : j ≠ m := hne 1 4 (by decide); have hkl : k ≠ l := hne 2 3 (by decide)
  have hkm : k ≠ m := hne 2 4 (by decide); have hlm : l ≠ m := hne 3 4 (by decide)
  have hj_not : j ∉ ({k, l, m} : Finset (Fin n)) := by simp [hjk, hjl, hjm]
  have hk_not : k ∉ ({l, m} : Finset (Fin n)) := by simp [hkl, hkm]
  have hl_not : l ∉ ({m} : Finset (Fin n)) := by simp [hlm]
  have hsub : ∀ x : Fin n, i ≠ x → ζ i - ζ x ≠ 0 := fun _ hix ↦ sub_ne_zero.mpr (hζ.ne hix)
  have hij := hsub j (hne 0 1 (by decide)); have hik := hsub k (hne 0 2 (by decide))
  have hil := hsub l (hne 0 3 (by decide)); have him := hsub m (hne 0 4 (by decide))
  let S : Finset (Fin n) := {j, k, l, m}
  have hprod : ∏ v ∈ S, (ζ i - ζ v) = (ζ i - ζ j) * (ζ i - ζ k) * (ζ i - ζ l) * (ζ i - ζ m) := by
    dsimp [S]
    rw [Finset.prod_insert hj_not, Finset.prod_insert hk_not, Finset.prod_insert hl_not,
      Finset.prod_singleton]; ring
  have herase : ∀ u ∈ S, 1 / ∏ v ∈ S.erase u, (ζ i - ζ v) =
      (ζ i - ζ u) / ((ζ i - ζ j) * (ζ i - ζ k) * (ζ i - ζ l) * (ζ i - ζ m)) := fun u hu ↦ by
    have hmul := Finset.mul_prod_erase S (fun v ↦ ζ i - ζ v) hu
    rw [hprod] at hmul
    have hu_ne : ζ i - ζ u ≠ 0 := by
      rcases (by simpa [S] using hu : u = j ∨ u = k ∨ u = l ∨ u = m) with rfl | rfl | rfl | rfl
      exacts [hij, hik, hil, him]
    rw [← hmul, one_div, div_eq_mul_inv, mul_inv_rev, mul_left_comm, mul_inv_cancel₀ hu_ne,
      mul_one]
  change heptagonFourSimplexF ζ i j k l m = ∑ u ∈ S, 1 / ∏ v ∈ S.erase u, (ζ i - ζ v)
  rw [Finset.sum_congr rfl herase]; dsimp [S]
  rw [Finset.sum_insert hj_not, Finset.sum_insert hk_not, Finset.sum_insert hl_not,
    Finset.sum_singleton, heptagonFourSimplexF_def]; ring

/-- Bridge from `heptagonFourSimplexF` to `simplexVector` on any $4$-simplex
`s = {i, j, k, l, m}` of `Fin 7`. -/
theorem heptagonFourSimplexF_eq_simplexVector {F : Type*} [Field F] {ζ : Fin 7 → F}
    (hζ : Function.Injective ζ) (s : Simplex 7) {i j k l m : Fin 7}
    (hidx : Function.Injective ![i, j, k, l, m]) (hs : s.val = {i, j, k, l, m}) :
    heptagonFourSimplexF ζ i j k l m = simplexVector s ζ i := by
  have hi_mem : i ∈ s := by change i ∈ s.val; rw [hs]; simp
  let T : Finset (Fin 7) := {j, k, l, m}
  have hi_not_T : i ∉ T := by
    simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hidx.ne (show (0 : Fin 5) ≠ 1 by decide), hidx.ne (show (0 : Fin 5) ≠ 2 by decide),
      hidx.ne (show (0 : Fin 5) ≠ 3 by decide), hidx.ne (show (0 : Fin 5) ≠ 4 by decide)⟩
  have hs_erase : s.val.erase i = T := by rw [hs]; exact Finset.erase_insert hi_not_T
  have hT_card : T.card = 4 := by
    have hsc := Set.powersetCard.card_eq s
    rw [hs, Finset.card_insert_of_notMem hi_not_T] at hsc; omega
  rw [simplexVector_of_mem ζ hi_mem, show 7 / 2 = 3 from rfl, hs_erase,
    heptagonFourSimplexF_eq_sum_erase hζ hidx]
  refine Finset.sum_nbij (fun u ↦ T.erase u)
    (fun u hu ↦ Finset.mem_powersetCard.mpr
      ⟨Finset.erase_subset u T, by rw [Finset.card_erase_of_mem hu, hT_card]⟩)
    (fun u₁ hu₁ u₂ _ heq ↦ ?_) (fun U hU ↦ ?_) (fun _ _ ↦ by rw [one_div])
  · by_contra hne
    have hmem : u₁ ∈ T.erase u₂ := Finset.mem_erase.mpr ⟨hne, hu₁⟩
    change T.erase u₁ = T.erase u₂ at heq
    rw [← heq] at hmem; exact (Finset.mem_erase.mp hmem).1 rfl
  · obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hU
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (by rw [Finset.card_sdiff_of_subset hsub, hT_card, hc])
    have huT : u ∈ T ∧ u ∉ U := Finset.mem_sdiff.mp (hu ▸ Finset.mem_singleton_self u)
    refine ⟨u, huT.1, ?_⟩
    ext z; simp only [Finset.mem_erase]
    exact ⟨fun ⟨hzne, hzT⟩ ↦ by
        by_contra hzU; exact hzne (Finset.mem_singleton.mp (hu ▸ Finset.mem_sdiff.mpr ⟨hzT, hzU⟩)),
      fun hzU ↦ ⟨fun hze ↦ huT.2 (hze ▸ hzU), hsub hzU⟩⟩

/-- Explicit $5$-component vector associated to a $4$-simplex with parameters `ζ : Fin 5 → F`. -/
def heptagonSimplexVec {F : Type*} [Field F] (ζ : Fin 5 → F) : Fin 5 → F :=
  ![heptagonFourSimplexF ζ 0 1 2 3 4, heptagonFourSimplexF ζ 1 0 2 3 4,
    heptagonFourSimplexF ζ 2 0 1 3 4, heptagonFourSimplexF ζ 3 0 1 2 4,
    heptagonFourSimplexF ζ 4 0 1 2 3]
theorem heptagonSimplexVec_def {F : Type*} [Field F] (ζ : Fin 5 → F) : heptagonSimplexVec ζ =
    ![heptagonFourSimplexF ζ 0 1 2 3 4, heptagonFourSimplexF ζ 1 0 2 3 4,
      heptagonFourSimplexF ζ 2 0 1 3 4, heptagonFourSimplexF ζ 3 0 1 2 4,
      heptagonFourSimplexF ζ 4 0 1 2 3] := rfl

/-- Moment vanishing `∑ i, heptagonSimplexVec ζ i * ζ i ^ m = 0` (`m < 3`) for distinct `ζ`. -/
theorem sum_heptagonSimplexVec_mul_pow_eq_zero {F : Type*} [Field F] {ζ : Fin 5 → F}
    (hζ : Function.Injective ζ) {m : ℕ} (hm : m < 3) :
    ∑ i : Fin 5, heptagonSimplexVec ζ i * ζ i ^ m = 0 := by
  have hinj : ∀ u : Fin 5, Function.Injective (ζ ∘ u.succAbove) :=
    fun u ↦ hζ.comp Fin.succAbove_right_injective
  have hg0 := sum_hexagonTetraVec_mul_pow_eq_zero (hinj 0) hm
  have hg1 := sum_hexagonTetraVec_mul_pow_eq_zero (hinj 1) hm
  have hg2 := sum_hexagonTetraVec_mul_pow_eq_zero (hinj 2) hm
  have hg3 := sum_hexagonTetraVec_mul_pow_eq_zero (hinj 3) hm
  have hg4 := sum_hexagonTetraVec_mul_pow_eq_zero (hinj 4) hm
  simp only [Fin.sum_univ_four, hexagonTetraVec_zero, hexagonTetraVec_one, hexagonTetraVec_two,
    hexagonTetraVec_three, Function.comp_apply, one_div] at hg0 hg1 hg2 hg3 hg4
  dsimp [Fin.succAbove] at hg0 hg1 hg2 hg3 hg4
  have hn : ∀ a b : Fin 5, a ≠ b → ζ a ≠ ζ b := fun _ _ h ↦ hζ.ne h
  rw [Fin.sum_univ_five, heptagonSimplexVec_def]
  simp only [Matrix.cons_val, heptagonFourSimplexF_def]
  rw [four_div_prod_eq_sum_inv (hn 0 1 (by decide)) (hn 0 2 (by decide)) (hn 0 3 (by decide))
      (hn 0 4 (by decide)),
    four_div_prod_eq_sum_inv (hn 1 0 (by decide)) (hn 1 2 (by decide)) (hn 1 3 (by decide))
      (hn 1 4 (by decide)),
    four_div_prod_eq_sum_inv (hn 2 0 (by decide)) (hn 2 1 (by decide)) (hn 2 3 (by decide))
      (hn 2 4 (by decide)),
    four_div_prod_eq_sum_inv (hn 3 0 (by decide)) (hn 3 1 (by decide)) (hn 3 2 (by decide))
      (hn 3 4 (by decide)),
    four_div_prod_eq_sum_inv (hn 4 0 (by decide)) (hn 4 1 (by decide)) (hn 4 2 (by decide))
      (hn 4 3 (by decide))]
  linear_combination hg0 + hg1 + hg2 + hg3 + hg4

/-- Explicit $6 \times 6$ matrix `m` of $4$-simplex rational functions on `{0, 1, 2, 3, 4, 5}`
inside `Fin 7`, where row `r` omits vertex `r`. -/
def heptagonSixMatrix {F : Type*} [Field F] (ζ : Fin 7 → F) : Matrix (Fin 6) (Fin 6) F :=
  let f := heptagonFourSimplexF ζ
  Matrix.of
    ![![0, f 1 2 3 4 5, f 2 1 3 4 5, f 3 1 2 4 5, f 4 1 2 3 5, f 5 1 2 3 4],
      ![f 0 2 3 4 5, 0, f 2 0 3 4 5, f 3 0 2 4 5, f 4 0 2 3 5, f 5 0 2 3 4],
      ![f 0 1 3 4 5, f 1 0 3 4 5, 0, f 3 0 1 4 5, f 4 0 1 3 5, f 5 0 1 3 4],
      ![f 0 1 2 4 5, f 1 0 2 4 5, f 2 0 1 4 5, 0, f 4 0 1 2 5, f 5 0 1 2 4],
      ![f 0 1 2 3 5, f 1 0 2 3 5, f 2 0 1 3 5, f 3 0 1 2 5, 0, f 5 0 1 2 3],
      ![f 0 1 2 3 4, f 1 0 2 3 4, f 2 0 1 3 4, f 3 0 1 2 4, f 4 0 1 2 3, 0]]
theorem heptagonSixMatrix_def {F : Type*} [Field F] (ζ : Fin 7 → F) : heptagonSixMatrix ζ =
    let f := heptagonFourSimplexF ζ
    Matrix.of
      ![![0, f 1 2 3 4 5, f 2 1 3 4 5, f 3 1 2 4 5, f 4 1 2 3 5, f 5 1 2 3 4],
        ![f 0 2 3 4 5, 0, f 2 0 3 4 5, f 3 0 2 4 5, f 4 0 2 3 5, f 5 0 2 3 4],
        ![f 0 1 3 4 5, f 1 0 3 4 5, 0, f 3 0 1 4 5, f 4 0 1 3 5, f 5 0 1 3 4],
        ![f 0 1 2 4 5, f 1 0 2 4 5, f 2 0 1 4 5, 0, f 4 0 1 2 5, f 5 0 1 2 4],
        ![f 0 1 2 3 5, f 1 0 2 3 5, f 2 0 1 3 5, f 3 0 1 2 5, 0, f 5 0 1 2 3],
        ![f 0 1 2 3 4, f 1 0 2 3 4, f 2 0 1 3 4, f 3 0 1 2 4, f 4 0 1 2 3, 0]] := rfl

/-- Entrywise identification of `heptagonSixMatrix ζ` with the restriction to `Fin 6` of
`simplexVector (simplexOmitting _ 6 r.castSucc _) ζ`. -/
theorem heptagonSixMatrix_apply_eq_simplexVector {F : Type*} [Field F] {ζ : Fin 7 → F}
    (hζ : Function.Injective ζ) (r c : Fin 6) :
    heptagonSixMatrix ζ r c =
      simplexVector (simplexOmitting (by decide) (6 : Fin 7) r.castSucc
        (Fin.castSucc_lt_last r).ne') ζ c.castSucc := by
  fin_cases r <;> fin_cases c <;>
    simp only [heptagonSixMatrix_def, Matrix.of_apply, Matrix.cons_val_succ', Fin.zero_eta,
      Fin.castSucc_zero]
  all_goals
    first
    | exact (simplexVector_of_notMem ζ (by simp)).symm
    | exact heptagonFourSimplexF_eq_simplexVector hζ _ (by decide) (by decide)

/-- Over a field `F` of characteristic zero, `(heptagonSixMatrix ζ).rank = 3` for every injective
`ζ : Fin 7 → F`. -/
theorem rank_heptagonSixMatrix {F : Type*} [Field F] [CharZero F] {ζ : Fin 7 → F}
    (hζ : Function.Injective ζ) : (heptagonSixMatrix ζ).rank = 3 := by
  let extZero : (Fin 6 → F) →ₗ[F] (Fin 7 → F) :=
    { toFun := fun v i ↦ if hi : (i : ℕ) < 6 then v ⟨i.val, hi⟩ else 0
      map_add' := fun u v ↦ funext fun i ↦ by dsimp; split_ifs <;> simp
      map_smul' := fun a v ↦ funext fun i ↦ by dsimp; split_ifs <;> simp }
  have hext_inj : Function.Injective extZero := fun u v h ↦
    funext fun c ↦ by simpa [extZero, c.isLt] using congr_fun h c.castSucc
  have hrow_ext : ∀ r : Fin 6, extZero ((heptagonSixMatrix ζ).row r) =
      simplexVector (simplexOmitting (by decide) (6 : Fin 7) r.castSucc
        (Fin.castSucc_lt_last r).ne') ζ := fun r ↦ by
    ext x; by_cases hx : (x : ℕ) < 6
    · have hcx : (⟨x.val, hx⟩ : Fin 6).castSucc = x := Fin.ext rfl
      simpa [extZero, hx, Matrix.row_apply, hcx] using
        heptagonSixMatrix_apply_eq_simplexVector hζ r ⟨x.val, hx⟩
    · have hx6 : x = 6 := Fin.ext (by have := x.isLt; omega)
      subst hx6
      have h0 : extZero ((heptagonSixMatrix ζ).row r) 6 = 0 := by simp [extZero]
      exact h0.trans (simplexVector_of_notMem ζ (by simp)).symm
  have himg : extZero '' Set.range (heptagonSixMatrix ζ).row =
      {simplexVector (simplexOmitting (by decide) (6 : Fin 7) x hqx) ζ |
        (x : Fin 7) (hqx : (6 : Fin 7) ≠ x)} := by
    ext w; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, Set.mem_ofPred]
    refine ⟨fun ⟨r, hr⟩ ↦ ⟨r.castSucc, (Fin.castSucc_lt_last r).ne', (hrow_ext r).symm.trans hr⟩,
      fun ⟨x, hqx, hw⟩ ↦ ?_⟩
    have hx6 : (x : ℕ) < 6 := by have := x.isLt; have := Fin.val_ne_of_ne hqx.symm; omega
    refine ⟨⟨x.val, hx6⟩, (hrow_ext ⟨x.val, hx6⟩).trans ?_⟩
    rw [← hw]; exact congrArg (simplexVector · ζ)
      ((simplexOmitting_inj_right (by decide) _ hqx).mpr (Fin.ext rfl))
  rw [Matrix.rank_eq_finrank_span_row,
    (Submodule.equivMapOfInjective extZero hext_inj _).finrank_eq, LinearMap.map_span, himg,
    finrank_span_simplexVector_simplexOmitting (by decide : 5 ≤ 7) hζ (6 : Fin 7)]

/-- Explicit $3 \times 3$ matrix `P_{246,135}` associated to the Pachner $3$-$3$ move on `Fin 7`
omitting `6`, expressed via ratios of $3 \times 3$ Vandermonde determinants. -/
def pachner33Matrix {F : Type*} [Field F] (ζ : Fin 7 → F) : Matrix (Fin 3) (Fin 3) F :=
  let V := fun i j k : Fin 7 ↦ vandermondeDet ζ ![i, j, k]
  Matrix.of
    ![![V 1 3 4 / V 1 3 5, V 1 4 5 / V 1 3 5, V 4 3 5 / V 1 3 5],
      ![V 1 3 2 / V 1 3 5, V 1 2 5 / V 1 3 5, V 2 3 5 / V 1 3 5],
      ![V 1 3 0 / V 1 3 5, V 1 0 5 / V 1 3 5, V 0 3 5 / V 1 3 5]]
theorem pachner33Matrix_def {F : Type*} [Field F] (ζ : Fin 7 → F) : pachner33Matrix ζ =
    let V := fun i j k : Fin 7 ↦ vandermondeDet ζ ![i, j, k]
    Matrix.of
      ![![V 1 3 4 / V 1 3 5, V 1 4 5 / V 1 3 5, V 4 3 5 / V 1 3 5],
        ![V 1 3 2 / V 1 3 5, V 1 2 5 / V 1 3 5, V 2 3 5 / V 1 3 5],
        ![V 1 3 0 / V 1 3 5, V 1 0 5 / V 1 3 5, V 0 3 5 / V 1 3 5]] := rfl

/-- Exact identification of `pachner33Matrix ζ` with `oddPachnerMatrixSquare` at `n = 7, q = 6`
(`pivotMove 6`, `beforeVerts = {1, 3, 5}`, `afterVerts = {0, 2, 4}`). -/
theorem pachner33Matrix_eq_oddPachnerMatrixSquare {F : Type*} [Field F] (ζ : Fin 7 → F) :
    pachner33Matrix ζ = oddPachnerMatrixSquare rfl (pivotMove (6 : Fin 7)) ζ := by
  have hbe : ((pivotMove (6 : Fin 7)).bEnum : Fin 3 → Fin 7) = ![1, 3, 5] :=
    PachnerMove.bEnum_def _ ▸ ofFinEmbEquiv_symm_coe_eq (pivotMove (6 : Fin 7)).beforeVerts
      ![1, 3, 5] (by decide) (by decide)
  have hce : ((pivotMove (6 : Fin 7)).cEnum : Fin 3 → Fin 7) = ![0, 2, 4] :=
    PachnerMove.cEnum_def _ ▸ ofFinEmbEquiv_symm_coe_eq (pivotMove (6 : Fin 7)).afterVerts
      ![0, 2, 4] (by decide) (by decide)
  ext i j
  rw [oddPachnerMatrixSquare_apply, pachnerMatrix_apply_eq_vandermondeDet_update, hbe, hce,
    pachner33Matrix_def]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, Matrix.cons_val_zero', Matrix.cons_val_succ'] <;>
    exact congrArg (fun u ↦ vandermondeDet ζ u / _) (funext fun t ↦ by fin_cases t <;> rfl)

/-- The determinant of `pachner33Matrix ζ` is a unit when `ζ : Fin 7 → F` is injective. -/
theorem isUnit_det_pachner33Matrix {F : Type*} [Field F] {ζ : Fin 7 → F}
    (hζ : Function.Injective ζ) : IsUnit (pachner33Matrix ζ).det := by
  rw [pachner33Matrix_eq_oddPachnerMatrixSquare]
  exact isUnit_det_oddPachnerMatrixSquare rfl (pivotMove (6 : Fin 7)) hζ

/-- `pachner33Matrix ζ` is invertible as a $3 \times 3$ matrix when `ζ : Fin 7 → F` is injective. -/
theorem isUnit_pachner33Matrix {F : Type*} [Field F] {ζ : Fin 7 → F}
    (hζ : Function.Injective ζ) : IsUnit (pachner33Matrix ζ) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_pachner33Matrix hζ)

/-- Every row of `pachner33Matrix ζ` sums to `1` when `ζ : Fin 7 → F` is injective. -/
theorem row_sum_pachner33Matrix {F : Type*} [Field F] {ζ : Fin 7 → F}
    (hζ : Function.Injective ζ) (i : Fin 3) : ∑ j : Fin 3, pachner33Matrix ζ i j = 1 := by
  rw [pachner33Matrix_eq_oddPachnerMatrixSquare]
  exact row_sum_pachnerMatrix (by decide : 3 ≤ 7) (pivotMove (6 : Fin 7)) hζ i

/-- Product expansion `(ζ j - ζ i) * (ζ k - ζ i) * (ζ k - ζ j)` of the $3 \times 3$ Vandermonde
determinant `vandermondeDet ζ ![i, j, k]`. -/
theorem vandermondeDet_three_eq {n : ℕ} {R : Type*} [CommRing R] (ζ : Fin n → R)
    (i j k : Fin n) :
    vandermondeDet ζ ![i, j, k] = (ζ j - ζ i) * (ζ k - ζ i) * (ζ k - ζ j) := by
  rw [vandermondeDet_def, Matrix.det_fin_three]; dsimp [Matrix.of_apply]; ring

/-- Sign relation between `vandermondeDet ζ ![i, j, k]` and `(ζ i - ζ j)(ζ i - ζ k)(ζ j - ζ k)`. -/
theorem vandermondeDet_three_eq_neg_falling_prod {n : ℕ} {R : Type*} [CommRing R] (ζ : Fin n → R)
    (i j k : Fin n) :
    vandermondeDet ζ ![i, j, k] = -((ζ i - ζ j) * (ζ i - ζ k) * (ζ j - ζ k)) := by
  rw [vandermondeDet_three_eq]; ring
/-- Input $3 \times 6$ $4$-simplex vector matrix (`01234, 01245, 02345`). -/
def heptagonInMatrix {F : Type*} [Field F] (ζ : Fin 7 → F) : Matrix (Fin 3) (Fin 6) F :=
  (heptagonSixMatrix ζ).submatrix ![5, 3, 1] id
theorem heptagonInMatrix_def {F : Type*} [Field F] (ζ : Fin 7 → F) :
    heptagonInMatrix ζ = (heptagonSixMatrix ζ).submatrix ![5, 3, 1] id := rfl
/-- Output $3 \times 6$ $4$-simplex vector matrix (`01235, 01345, 12345`). -/
def heptagonOutMatrix {F : Type*} [Field F] (ζ : Fin 7 → F) : Matrix (Fin 3) (Fin 6) F :=
  (heptagonSixMatrix ζ).submatrix ![4, 2, 0] id
theorem heptagonOutMatrix_def {F : Type*} [Field F] (ζ : Fin 7 → F) :
    heptagonOutMatrix ζ = (heptagonSixMatrix ζ).submatrix ![4, 2, 0] id := rfl
/-- Explicit $3 \times 6$ local Pachner $3$-$3$ matrix-vector relation (`01234, 01245, 02345 →
01235, 01345, 12345`). -/
theorem pachner33Matrix_mul_heptagonInMatrix {F : Type*} [Field F] {ζ : Fin 7 → F}
    (hζ : Function.Injective ζ) :
    pachner33Matrix ζ * heptagonInMatrix ζ = heptagonOutMatrix ζ := by
  have hs : ∀ a b : Fin 7, a ≠ b → ζ a - ζ b ≠ 0 := fun _ _ h ↦ sub_ne_zero.mpr (hζ.ne h)
  have := hs 0 1 (by decide); have := hs 0 2 (by decide); have := hs 0 3 (by decide)
  have := hs 0 4 (by decide); have := hs 0 5 (by decide); have := hs 1 0 (by decide)
  have := hs 1 2 (by decide); have := hs 1 3 (by decide); have := hs 1 4 (by decide)
  have := hs 1 5 (by decide); have := hs 2 0 (by decide); have := hs 2 1 (by decide)
  have := hs 2 3 (by decide); have := hs 2 4 (by decide); have := hs 2 5 (by decide)
  have := hs 3 0 (by decide); have := hs 3 1 (by decide); have := hs 3 2 (by decide)
  have := hs 3 4 (by decide); have := hs 3 5 (by decide); have := hs 4 0 (by decide)
  have := hs 4 1 (by decide); have := hs 4 2 (by decide); have := hs 4 3 (by decide)
  have := hs 4 5 (by decide); have := hs 5 0 (by decide); have := hs 5 1 (by decide)
  have := hs 5 2 (by decide); have := hs 5 3 (by decide); have := hs 5 4 (by decide)
  ext i c; rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases c <;>
    simp only [pachner33Matrix_def, heptagonInMatrix_def, heptagonOutMatrix_def,
      heptagonSixMatrix_def, Matrix.submatrix_apply, id_eq, Matrix.of_apply,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val,
      vandermondeDet_three_eq, heptagonFourSimplexF_def, mul_zero, add_zero, zero_add] <;>
    field_simp <;> ring
/-- Explicit $4 \times 4$ matrix with two identical top rows `[1, 1, 1, 1]`. -/
def heptagonRepeatedVandermondeMatrix {n : ℕ} {R : Type*} [CommRing R] (ζ : Fin n → R)
    (a b c d : Fin n) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![1, 1, 1, 1], ![1, 1, 1, 1], ![ζ a, ζ b, ζ c, ζ d],
    ![ζ a ^ 2, ζ b ^ 2, ζ c ^ 2, ζ d ^ 2]]
theorem heptagonRepeatedVandermondeMatrix_def {n : ℕ} {R : Type*} [CommRing R] (ζ : Fin n → R)
    (a b c d : Fin n) : heptagonRepeatedVandermondeMatrix ζ a b c d =
      Matrix.of ![![1, 1, 1, 1], ![1, 1, 1, 1], ![ζ a, ζ b, ζ c, ζ d],
        ![ζ a ^ 2, ζ b ^ 2, ζ c ^ 2, ζ d ^ 2]] := rfl
/-- `(heptagonRepeatedVandermondeMatrix ζ a b c d).det = 0` because rows `0` and `1` coincide. -/
theorem det_heptagonRepeatedVandermondeMatrix_eq_zero {n : ℕ} {R : Type*} [CommRing R]
    (ζ : Fin n → R) (a b c d : Fin n) :
    (heptagonRepeatedVandermondeMatrix ζ a b c d).det = 0 :=
  Matrix.det_zero_of_row_eq (show (0 : Fin 4) ≠ 1 by decide) rfl
/-- Cofactor expansion of `heptagonRepeatedVandermondeMatrix` along row `0` equals
`V(b, c, d) - V(a, c, d) + V(a, b, d) - V(a, b, c)`. -/
theorem det_heptagonRepeatedVandermondeMatrix_eq_alternating_sum {n : ℕ} {R : Type*} [CommRing R]
    (ζ : Fin n → R) (a b c d : Fin n) :
    (heptagonRepeatedVandermondeMatrix ζ a b c d).det =
      vandermondeDet ζ ![b, c, d] - vandermondeDet ζ ![a, c, d] +
        vandermondeDet ζ ![a, b, d] - vandermondeDet ζ ![a, b, c] := by
  rw [heptagonRepeatedVandermondeMatrix_def, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [vandermondeDet_three_eq, Matrix.submatrix_apply, Matrix.of_apply, Matrix.cons_val,
    Matrix.det_fin_three, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  dsimp [Fin.succAbove]; ring
/-- Four-point alternating $3 \times 3$ Vandermonde identity
`V(b, c, d) - V(a, c, d) + V(a, b, d) - V(a, b, c) = 0`. -/
theorem heptagon_vandermondeDet_four_alternating_eq_zero {n : ℕ} {R : Type*} [CommRing R]
    (ζ : Fin n → R) (a b c d : Fin n) :
    vandermondeDet ζ ![b, c, d] - vandermondeDet ζ ![a, c, d] +
      vandermondeDet ζ ![a, b, d] - vandermondeDet ζ ![a, b, c] = 0 := by
  rw [← det_heptagonRepeatedVandermondeMatrix_eq_alternating_sum,
    det_heptagonRepeatedVandermondeMatrix_eq_zero]
/-- Injectivity of the rational evaluation tuple `![0, 1, 2] : Fin 3 → ℚ`. -/
theorem heptagon_ratZeta_injective : Function.Injective (![0, 1, 2] : Fin 3 → ℚ) := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all
/-- **Erratum disproof**: at `ζ = ![0, 1, 2] : Fin 3 → ℚ`, `vandermondeDet ζ ![0, 1, 2]` (`= 2`)
does not equal `(ζ 0 - ζ 1) * (ζ 0 - ζ 2) * (ζ 1 - ζ 2)` (`= -2`). -/
theorem vandermondeDet_three_ne_falling_prod_rat :
    let ζ : Fin 3 → ℚ := ![0, 1, 2]
    vandermondeDet ζ ![0, 1, 2] ≠ (ζ 0 - ζ 1) * (ζ 0 - ζ 2) * (ζ 1 - ζ 2) := by
  intro ζ; rw [vandermondeDet_three_eq]; simp only [ζ, Matrix.cons_val]; norm_num
/-- Falling-product Vandermonde expression `V'(i, j, k) = (ζ i - ζ j)(ζ i - ζ k)(ζ j - ζ k)`. -/
def heptagonFallingVandermonde {n : ℕ} {R : Type*} [CommRing R] (ζ : Fin n → R)
    (i j k : Fin n) : R :=
  (ζ i - ζ j) * (ζ i - ζ k) * (ζ j - ζ k)
theorem heptagonFallingVandermonde_def {n : ℕ} {R : Type*} [CommRing R] (ζ : Fin n → R)
    (i j k : Fin n) :
    heptagonFallingVandermonde ζ i j k = (ζ i - ζ j) * (ζ i - ζ k) * (ζ j - ζ k) := rfl
/-- **Sharp ratio-invariance repair**: replacing `vandermondeDet` by `heptagonFallingVandermonde`
produces the identical $3 \times 3$ ratio matrix `pachner33Matrix ζ`, since `-1` cancels. -/
theorem pachner33Matrix_eq_fallingVandermonde_ratio {F : Type*} [Field F] (ζ : Fin 7 → F) :
    let V' := heptagonFallingVandermonde ζ
    pachner33Matrix ζ =
      Matrix.of
        ![![V' 1 3 4 / V' 1 3 5, V' 1 4 5 / V' 1 3 5, V' 4 3 5 / V' 1 3 5],
          ![V' 1 3 2 / V' 1 3 5, V' 1 2 5 / V' 1 3 5, V' 2 3 5 / V' 1 3 5],
          ![V' 1 3 0 / V' 1 3 5, V' 1 0 5 / V' 1 3 5, V' 0 3 5 / V' 1 3 5]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [pachner33Matrix_def, Matrix.of_apply, Matrix.cons_val_zero',
      Matrix.cons_val_succ', vandermondeDet_three_eq_neg_falling_prod,
      heptagonFallingVandermonde_def, neg_div_neg_eq]
end Heptagon
end Papers.arxiv_2407_07131
