module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "Hindrance from a wasteful
   partial linkage", arXiv:2410.19583v2, https://arxiv.org/abs/2410.19583. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19583.UnpopularElimination

/-!
# Section 3.2 (Part 2): Key Lemma and Corollaries for Unpopular Elimination

Continuation of Section 3.2 of Attila Joó, *Hindrance from a wasteful partial linkage*
(`arXiv:2410.19583v2`), formalized under standard Lean axioms. Building on the recursive sequence
`iterWeb` and `no_lot_trail_to_Un` (`clm: no lot trail to Un`) from `UnpopularElimination.lean`,
this module establishes:

1. **Key induction lemma (`iterWeb_key_no_kappa`)**: for infinite regular $\kappa := |\widehat{A}|$
   with $|\widehat{B}| < \kappa$, for every $n < \omega$:
   - `(i_n)` there is no $\kappa$-sized set of disjoint `(iterWeb L n)`-augmenting trails;
   - `(ii_n)` there is no $\kappa$-sized set of disjoint `(iterWeb L n)`-alternating
     $\widehat{A} W_n$-trails.
2. **Intersection bound (`card_hatB_inter_hatA_lt`)**:
   `#↥((iterWeb L n).hatB ∩ L.hatA) < #↥L.hatA` for every $n < \omega$.
3. **Popular-witness survival (`card_lose_augmenting_lt`)**:
   if $v \in O_n$ and $\mathcal{T}$ is a $v$-joint $\kappa$-set of $\mathcal{L}_n$-augmenting
   trails, then strictly fewer than $\kappa$ trails in $\mathcal{T}$ fail to remain
   $\mathcal{L}_{n+1}$-augmenting.
4. **Monotonicity of popularity (`popularSet_mono`)**: $O_n \subseteq O_{n+1}$ for every
   $n < \omega$.
5. **Cardinality of $O_n$ (`card_popularSet_lt`)**: $|O_n| < \kappa$ for every $n < \omega$.

## Main declarations

- `Papers.arxiv_2410_19583.IsAlternatingTo`
- `Papers.arxiv_2410_19583.iterWeb_key_no_kappa`
- `Papers.arxiv_2410_19583.card_hatB_inter_hatA_lt`
- `Papers.arxiv_2410_19583.card_lose_augmenting_lt`
- `Papers.arxiv_2410_19583.popularSet_mono`
- `Papers.arxiv_2410_19583.card_popularSet_lt`

## Source correspondence

- Section 3.2 (`arXiv:2410.19583v2`): `lem: key lemma` (`iterWeb_key_no_kappa`),
  `cor: few arrives to A` (`card_hatB_inter_hatA_lt`), `cor: less than k lose`
  (`card_lose_augmenting_lt`), `cor: On grows` (`popularSet_mono`), and `cor: On small`
  (`card_popularSet_lt`). Note that regularity `(hreg : (#↥L.hatA).IsRegular)` alone already
  implies `ℵ₀ ≤ #↥L.hatA`, while uncountability `ℵ₁ ≤ #↥L.hatA` is needed only when taking
  countable unions at stage $\omega$ in Section 3.3 (`MainTheorem.lean`).

## Formalization Notes

All five statements in this module hold verbatim as stated in `arXiv:2410.19583v2`. Two local
case-analysis steps in the paper's proofs (`lem: key lemma` lines 554–564, where an
$\mathcal{L}_n$-alternating trail that is $\mathcal{L}_{n+1}$-augmenting but not
$\mathcal{L}_n$-augmenting can also terminate in
$(B_n \cap \mathsf{ter}(\mathcal{P}_n)) \setminus \mathsf{ter}(\mathcal{P}_{n+1}) \subseteq W_n$,
and `cor: less than k lose` lines 587–590, where truncating at the first hit of
$W_n \cup N^-_{D_n}(U_n)$ can fail the alternating go-back rule upon one-edge extension) are
handled cleanly in the proofs below and documented with real-carrier witnesses in
`BipartiteCorollary.lean` (`key_lemma_step_terVert_mem_B0_counterexample`,
`cor_less_than_k_lose_first_hit_counterexample`) and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2410_19583

open Cardinal Ordinal Set

universe u

section KeyLemmaAndCorollaries

variable {V : Type u}

/-- A trail `T` is an `M`-alternating $\widehat{A} W$-trail if it is `M`-alternating and
terminates in `W`. -/
def IsAlternatingTo (M : PartiallyLinkedWeb V) (W : Set V) (T : Trail V) : Prop :=
  IsAlternatingTrail M T ∧ T.terVert ∈ W

/-- Definitional unfolding of `IsAlternatingTo`. -/
lemma isAlternatingTo_def (M : PartiallyLinkedWeb V) (W : Set V) (T : Trail V) :
    IsAlternatingTo M W T = (IsAlternatingTrail M T ∧ T.terVert ∈ W) := rfl

/-- Key induction lemma (`arXiv:2410.19583v2`, Section 3.2, `lem: key lemma`):
if `κ := #↥L.hatA` is regular and `#↥L.hatB < κ`, then for every $n < \omega$:
- `(i_n)` there is no `κ`-sized set of disjoint `(iterWeb L n)`-augmenting trails;
- `(ii_n)` there is no `κ`-sized set of disjoint `(iterWeb L n)`-alternating
  $\widehat{A} W_n$-trails. -/
theorem iterWeb_key_no_kappa (L : PartiallyLinkedWeb V)
    (hreg : (#↥L.hatA).IsRegular) (hBA : #↥L.hatB < #↥L.hatA) :
    ∀ n : ℕ,
      (¬ ∃ 𝒯 : Set (Trail V), #↥𝒯 = #↥L.hatA ∧ AreDisjoint 𝒯 ∧
        ∀ T ∈ 𝒯, IsAugmentingTrail (iterWeb L n) T) ∧
      (¬ ∃ 𝒯 : Set (Trail V), #↥𝒯 = #↥L.hatA ∧ AreDisjoint 𝒯 ∧
        ∀ T ∈ 𝒯, IsAlternatingTo (iterWeb L n) (Wn L n) T) := by
  classical
  let κ : Cardinal.{u} := #↥L.hatA
  have hinf : ℵ₀ ≤ κ := hreg.aleph0_le
  have hstep_ii : ∀ n : ℕ,
      (¬ ∃ 𝒯 : Set (Trail V), #↥𝒯 = κ ∧ AreDisjoint 𝒯 ∧
        ∀ T ∈ 𝒯, IsAugmentingTrail (iterWeb L n) T) →
      ¬ ∃ 𝒯 : Set (Trail V), #↥𝒯 = κ ∧ AreDisjoint 𝒯 ∧
        ∀ T ∈ 𝒯, IsAlternatingTo (iterWeb L n) (Wn L n) T := by
    intro n hno_i ⟨𝒯, hcard, hdisj, h𝒯⟩
    let M := iterWeb L n
    obtain ⟨𝒯', h𝒯'_sub, h𝒯'_card, h𝒯'_strong⟩ :=
      exists_stronglyDisjoint_of_infinite M hdisj hinf hcard
    have h𝒯' : ∀ T ∈ 𝒯', IsAlternatingTo M (Wn L n) T := fun T hT ↦ h𝒯 T (h𝒯'_sub hT)
    have hex_ext : ∀ T : ↥𝒯', ∃ w ∈ M.unpopularSet, ∃ T' : Trail V,
        IsAugmentingTrail M T' ∧ T'.inVert = T.1.inVert ∧ T'.terVert = w ∧
        T'.vertSet ⊆ T.1.vertSet ∪
          (⋃ P ∈ {P ∈ M.P | (P.vertSet ∩ T.1.vertSet).Nonempty}, P.vertSet) ∪ {w} := by
      rintro ⟨T, hT⟩
      have hW := (h𝒯' T hT).2
      rcases mem_trailVertSet_iff.mp hW.1 with ⟨P, hP, hterP⟩
      have hne0 := stepWebB_isSeparator M P (M.isPartialLinkage.1 P hP)
      have hne : (P.vertSet ∩ (stepWeb M).B).Nonempty := hne0
      let k := P.firstIndexIn (stepWeb M).B hne
      let P' := P.initialSegmentTo (stepWeb M).B hne
      have hk_lt : k < P.verts.length := P.firstIndexIn_lt (stepWeb M).B hne
      have hk_mem : P.verts[k] ∈ (stepWeb M).B := P.verts_firstIndexIn_mem (stepWeb M).B hne
      have hk_notB : P.verts[k] ∉ M.B := fun hkB ↦ by
        have hP_xy := isXYPath_iff.mp (M.isPartialLinkage.1 P hP)
        rcases List.mem_iff_getElem.mp hterP with ⟨j, hj, hjter⟩
        have hter_notP' : T.terVert ∉ trailVertSet (stepWeb M).P := hW.2
        have hjk : k < j := by
          by_contra hle
          have hmemP' : T.terVert ∈ P'.vertSet := by
            rw [← hjter, Trail.mem_vertSet_iff]
            dsimp only [P']
            rw [Trail.initialSegmentTo_def, Trail.verts_prefixUpTo, List.mem_take_iff_getElem]
            exact ⟨j, by omega, rfl⟩
          exact hter_notP' (mem_trailVertSet_iff.mpr
            ⟨P', (mem_stepWeb_P_iff M).mpr ⟨P, hP, hne, rfl⟩, hmemP'⟩)
        have hnot_last : k + 1 < P.verts.length := by omega
        by_cases hk0 : k = 0
        · have hD : M.D.Adj P.verts[0] P.verts[1] :=
            List.isChain_iff_getElem.mp hP_xy.1.1.1 0 (by omega)
          have hPk0 : P.verts[0] = P.verts[k] := by congr 1; exact hk0.symm
          exact M.no_out_B (hPk0 ▸ hkB) hD
        · have hk_int : P.verts[k] ∈ P.interiorVerts :=
            P.mem_interiorVerts_iff.mpr ⟨k, Nat.pos_of_ne_zero hk0, hnot_last, rfl⟩
          exact hP_xy.2.2.2 _ hk_int (Or.inr hkB)
      have hk_Nin : P.verts[k] ∈ strictInNeigh M.D M.unpopularSet := by
        rcases hk_mem with ⟨hB, _⟩ | hNin
        · exact (hk_notB hB).elim
        · exact hNin
      obtain ⟨hnotU, w, hwU, hadj⟩ := hk_Nin
      have hw_not_T : w ∉ T.vertSet := fun hwT ↦ by
        rcases List.mem_iff_getElem.mp hwT with ⟨i, hi, hiw⟩
        by_cases hil : i + 1 < T.verts.length
        · exact (h𝒯' T hT).1.notMem_hatB_of_lt_last hil (hiw ▸ M.unpopularSet_subset_hatB hwU)
        · have heq : T.verts.length - 1 = i := by omega
          have hter_w : T.terVert = w := by
            rw [Trail.terVert_eq_getLast_idx]
            calc T.verts[T.verts.length - 1] = T.verts[i] := by congr 1
              _ = w := hiw
          exact Set.disjoint_left.mp M.disjoint_hatB_trailVertSet
            (M.unpopularSet_subset_hatB hwU) (hter_w ▸ hW.1)
      have hw_not_P_set : w ∉ trailVertSet M.P :=
        Set.disjoint_left.mp M.disjoint_hatB_trailVertSet (M.unpopularSet_subset_hatB hwU)
      let tailSet : Set V := {x : V | ∃ m : ℕ, ∃ hm : m < P.verts.length, k < m ∧ P.verts[m] = x}
      have hter_tail : T.terVert ∈ tailSet := by
        rcases List.mem_iff_getElem.mp hterP with ⟨j, hj, hjter⟩
        have hjk : k < j := by
          by_contra hle
          have hmemP' : T.terVert ∈ P'.vertSet := by
            rw [← hjter, Trail.mem_vertSet_iff]
            dsimp only [P']
            rw [Trail.initialSegmentTo_def, Trail.verts_prefixUpTo, List.mem_take_iff_getElem]
            exact ⟨j, by omega, rfl⟩
          exact hW.2 (mem_trailVertSet_iff.mpr
            ⟨P', (mem_stepWeb_P_iff M).mpr ⟨P, hP, hne, rfl⟩, hmemP'⟩)
        exact ⟨j, hj, hjk, hjter⟩
      have hex_r : ∃ r : ℕ, ∃ hr : r < T.verts.length, T.verts[r] ∈ tailSet :=
        ⟨T.verts.length - 1, Nat.sub_lt T.verts_pos_length Nat.one_pos,
          by simpa [Trail.terVert_eq_getLast_idx] using hter_tail⟩
      let r := Nat.find hex_r
      have hr_spec := Nat.find_spec hex_r
      have hr_lt : r < T.verts.length := hr_spec.1
      have hr_min : ∀ i < r, ∀ hi : i < T.verts.length, T.verts[i] ∉ tailSet := fun i hi hi_len ↦
        fun hmem ↦ Nat.find_min hex_r hi ⟨hi_len, hmem⟩
      rcases hr_spec.2 with ⟨m, hm_lt, hkm, hPm_eq⟩
      let T0 := T.prefixUpTo r
      have hT0_alt : IsAlternatingTrail M T0 :=
        isAlternatingTrail_prefixUpTo_of_fresh (h𝒯' T hT).1 hr_lt fun i hi heq ↦
          hr_min i hi (hi.trans hr_lt) (heq ▸ ⟨m, hm_lt, hkm, hPm_eq⟩)
      have hT0_no_tail : ∀ i, ∀ hi : i + 1 < T0.verts.length, T0.verts[i] ∉ tailSet := by
        intro i hi
        have hlen0 : T0.verts.length = r + 1 := by
          simp [T0, Trail.verts_prefixUpTo, List.length_take]; omega
        have hir : i < r := by omega
        have hiT : i < T.verts.length := hir.trans hr_lt
        have hget0 : T0.verts[i] = T.verts[i] := by
          simp [T0, Trail.verts_prefixUpTo, List.getElem_take]
        rw [hget0]
        exact hr_min i hir hiT
      have hwalk : ∀ d : ℕ, k + 1 ≤ m - d → ∃ Q : Trail V,
          IsAlternatingTrail M Q ∧ Q.inVert = T.inVert ∧
          Q.terVert = P.verts[m - d]'(by omega) ∧
          Q.vertSet ⊆ T0.vertSet ∪ {x | ∃ t : ℕ, m - d ≤ t ∧ ∃ ht : t < P.verts.length,
            P.verts[t] = x} ∧
          (∀ e ∈ Q.arcSet, e ∈ T0.arcSet ∨
            ∃ t : ℕ, m - d ≤ t ∧ ∃ ht : t + 1 < P.verts.length,
              e = (P.verts[t + 1], P.verts[t])) := by
        intro d
        induction d with
        | zero =>
          intro _
          refine ⟨T0, hT0_alt, T.inVert_prefixUpTo r, ?_, Set.subset_union_left,
            fun _ he ↦ Or.inl he⟩
          have heq0 : P.verts[m - 0]'(by omega) = P.verts[m] := by congr 1
          rw [heq0, Trail.terVert_prefixUpTo T hr_lt, hPm_eq]
        | succ d ih =>
          intro hkm_d
          obtain ⟨Q, hQ_alt, hQ_in, hQ_ter, hQ_vert, hQ_arc⟩ := ih (by omega)
          let idx := m - (d + 1)
          have hidx_next : m - d = idx + 1 := by omega
          have hidx1_lt : idx + 1 < P.verts.length := by omega
          have hm_d_lt : m - d < P.verts.length := by omega
          have hPm_eq_idx : P.verts[m - d]'hm_d_lt = P.verts[idx + 1]'hidx1_lt := by
            congr 1
          have harcP : (P.verts[idx], P.verts[idx + 1]) ∈ P.arcSet := by
            rw [Trail.mem_arcSet_iff, Trail.arcList_def]
            have hzip_len : idx < (P.verts.zip P.verts.tail).length := by
              rw [List.length_zip, List.length_tail]; omega
            have hzip : (P.verts.zip P.verts.tail)[idx] =
                (P.verts[idx], P.verts.tail[idx]'(by rw [List.length_tail]; omega)) :=
              List.getElem_zip
            have hmem := List.getElem_mem hzip_len
            rw [hzip, List.getElem_tail] at hmem
            exact hmem
          have harc_trail : (P.verts[idx], P.verts[idx + 1]) ∈ trailArcSet M.P :=
            mem_trailArcSet_iff.mpr ⟨P, hP, harcP⟩
          have hvnot : P.verts[idx] ∉ Q.vertSet := by
            intro hvQ
            rcases hQ_vert hvQ with hvT0 | ⟨t, htm, ht, hPt⟩
            · rcases List.mem_iff_getElem.mp hvT0 with ⟨i, hi, hi_eq⟩
              have hlen0 : T0.verts.length = r + 1 := by
                simp [T0, Trail.verts_prefixUpTo, List.length_take]; omega
              have hir : i ≤ r := by omega
              rcases hir.eq_or_lt with rfl | hlt
              · have htr : T0.verts[r]'(by rw [hlen0]; omega) = P.verts[m] := by
                  have hter0 : T0.verts[r]'(by rw [hlen0]; omega) = T0.terVert := by
                    rw [Trail.terVert_eq_getLast_idx]; congr 1; omega
                  rw [hter0, Trail.terVert_prefixUpTo T hr_lt, hPm_eq]
                have hP_xy := isXYPath_iff.mp (M.isPartialLinkage.1 P hP)
                have hinj := List.nodup_iff_injective_getElem.mp hP_xy.1.2
                have hmeq : (⟨m, hm_lt⟩ : Fin P.verts.length) = ⟨idx, by omega⟩ :=
                  hinj (htr.symm.trans hi_eq)
                have : m = idx := Fin.mk.inj hmeq
                omega
              · have hget0 : T0.verts[i] = T.verts[i] := by
                  simp [T0, Trail.verts_prefixUpTo, List.getElem_take]
                have hiT : i < T.verts.length := hlt.trans hr_lt
                have hTi : T.verts[i]'hiT = P.verts[idx] := hget0.symm.trans hi_eq
                exact hr_min i hlt hiT ⟨idx, by omega, by omega, hTi.symm⟩
            · have hP_xy := isXYPath_iff.mp (M.isPartialLinkage.1 P hP)
              have hinj := List.nodup_iff_injective_getElem.mp hP_xy.1.2
              have hteq : (⟨t, ht⟩ : Fin P.verts.length) = ⟨idx, by omega⟩ := hinj hPt
              have : t = idx := Fin.mk.inj hteq
              omega
          have harc_rev : (P.verts[idx], Q.terVert) ∈ trailArcSet M.P := by
            rw [hQ_ter, hPm_eq_idx]
            exact harc_trail
          have hQ'_alt : IsAlternatingTrail M (Q.snoc P.verts[idx]) :=
            IsAlternatingTrail.snoc_backward hQ_alt hvnot harc_rev
          refine ⟨Q.snoc P.verts[idx], hQ'_alt, by simpa using hQ_in, Trail.terVert_snoc _ _,
            ?_, ?_⟩
          · rw [Trail.vertSet_snoc]
            refine Set.insert_subset_iff.mpr
              ⟨Or.inr ⟨idx, le_rfl, by omega, rfl⟩, fun x hx ↦ ?_⟩
            rcases hQ_vert hx with hx0 | ⟨t, htm, ht, hPt⟩
            · exact Or.inl hx0
            · exact Or.inr ⟨t, by omega, ht, hPt⟩
          · intro e he
            rw [Trail.arcSet_snoc, Set.mem_insert_iff] at he
            rcases he with rfl | heQ
            · right; exact ⟨idx, le_rfl, hidx1_lt, by rw [hQ_ter, hPm_eq_idx]⟩
            · rcases hQ_arc e heQ with h0 | ⟨t, htm, ht1, heqt⟩
              · exact Or.inl h0
              · exact Or.inr ⟨t, by omega, ht1, heqt⟩
      obtain ⟨Q, hQ_alt, hQ_in, hQ_ter, hQ_vert, hQ_arc⟩ := hwalk (m - (k + 1)) (by omega)
      have hm_sub : m - (m - (k + 1)) = k + 1 := by omega
      have hk1_lt : k + 1 < P.verts.length := by omega
      have hQ_ter_k1 : Q.terVert = P.verts[k + 1]'hk1_lt := by
        rw [hQ_ter]; congr 1
      have harc_k : (P.verts[k], P.verts[k + 1]'hk1_lt) ∈ P.arcSet := by
        rw [Trail.mem_arcSet_iff, Trail.arcList_def]
        have hzip_len : k < (P.verts.zip P.verts.tail).length := by
          rw [List.length_zip, List.length_tail]; omega
        have hzip : (P.verts.zip P.verts.tail)[k] =
            (P.verts[k], P.verts.tail[k]'(by rw [List.length_tail]; omega)) := List.getElem_zip
        have hmem := List.getElem_mem hzip_len
        rw [hzip, List.getElem_tail] at hmem
        exact hmem
      have harc_k_trail : (P.verts[k], P.verts[k + 1]'hk1_lt) ∈ trailArcSet M.P :=
        mem_trailArcSet_iff.mpr ⟨P, hP, harc_k⟩
      have hback_k : M.revDigraph.Adj Q.terVert P.verts[k] := by
        rw [hQ_ter_k1]; exact Or.inr harc_k_trail
      have hnot_D_k : ¬ M.D.Adj P.verts[k + 1] P.verts[k] := fun hD ↦
        M.isOriented hD (M.adj_of_mem_trailArcSet harc_k_trail)
      have hfresh_k : (Q.terVert, P.verts[k]) ∉ Q.arcSet := by
        intro harc_Q
        rw [hQ_ter_k1] at harc_Q
        rcases hQ_arc _ harc_Q with harc_T0 | ⟨t, htm, ht1, heq⟩
        · rw [Trail.mem_arcSet_iff, Trail.arcList_def] at harc_T0
          obtain ⟨i, hi, hei⟩ := List.mem_iff_getElem.mp harc_T0
          rw [List.length_zip, List.length_tail] at hi
          have hzip : (T0.verts.zip T0.verts.tail)[i] =
              (T0.verts[i]'(by omega), T0.verts.tail[i]'(by rw [List.length_tail]; omega)) :=
            List.getElem_zip
          rw [hzip, List.getElem_tail] at hei
          have hsrc : T0.verts[i]'(by omega) = P.verts[k + 1] := (Prod.ext_iff.mp hei).1
          exact hT0_no_tail i (by omega) ⟨k + 1, hk1_lt, Nat.lt_succ_self k, hsrc.symm⟩
        · have hp := (Prod.ext_iff.mp heq).1
          have hP_xy := isXYPath_iff.mp (M.isPartialLinkage.1 P hP)
          have hinj := List.nodup_iff_injective_getElem.mp hP_xy.1.2
          have heq_idx : (⟨k + 1, hk1_lt⟩ : Fin P.verts.length) = ⟨t + 1, ht1⟩ := hinj hp
          have : k + 1 = t + 1 := Fin.mk.inj heq_idx
          omega
      have hw_not_Q : w ∉ Q.vertSet := fun hwQ ↦ by
        rcases hQ_vert hwQ with hwT0 | ⟨t, _, _, rfl⟩
        · exact hw_not_T (Trail.vertSet_prefixUpTo_subset T r hwT0)
        · exact hw_not_P_set (mem_trailVertSet_iff.mpr ⟨P, hP, Trail.mem_vertSet_iff.mpr
            (List.getElem_mem _)⟩)
      have hw_ne_Pk : w ≠ P.verts[k] := fun heq ↦ hnotU (heq ▸ hwU)
      have hw_not_Qk : w ∉ (Q.snoc P.verts[k]).vertSet := by
        rw [Trail.vertSet_snoc, Set.mem_insert_iff]
        rintro (rfl | hwQ)
        · exact hw_ne_Pk rfl
        · exact hw_not_Q hwQ
      let Qk := Q.snoc P.verts[k]
      have hadj_w : M.revDigraph.Adj Qk.terVert w := by
        rw [Trail.terVert_snoc]
        refine Or.inl ⟨hadj, fun harc ↦ ?_⟩
        rcases mem_trailArcSet_iff.mp harc with ⟨P'', hP'', harcP''⟩
        exact hw_not_P_set
          (mem_trailVertSet_iff.mpr ⟨P'', hP'', (Trail.vertSet_of_mem_arcSet harcP'').2⟩)
      have hfresh_w : (Qk.terVert, w) ∉ Qk.arcSet := fun harc ↦
        hw_not_Qk (Trail.vertSet_of_mem_arcSet harc).2
      let Qw := Qk.snoc w
      have htr_w : IsTrail M.revDigraph Qw :=
        (hQ_alt.isTrail.snoc hback_k hfresh_k).snoc hadj_w hfresh_w
      have hlen_Q : 1 ≤ Q.verts.length := Q.verts_pos_length
      have hlen_Qk : Qk.verts.length = Q.verts.length + 1 := by
        simp [Qk, Trail.verts_snoc]
      have hlen_Qw : Qw.verts.length = Q.verts.length + 2 := by
        simp [Qw, Qk, Trail.verts_snoc]
      have hget_Q : ∀ (i : ℕ) (hi : i < Q.verts.length),
          Qw.verts[i]'(by rw [hlen_Qw]; omega) = Q.verts[i]'hi := fun i hi ↦ by
        have hi_k : i < Qk.verts.length := by rw [hlen_Qk]; omega
        calc Qw.verts[i]'(by rw [hlen_Qw]; omega)
            = Qk.verts[i]'hi_k := by
              simp only [Qw, Trail.verts_snoc]; exact List.getElem_append_left hi_k
          _ = Q.verts[i]'hi := by
              simp only [Qk, Trail.verts_snoc]; exact List.getElem_append_left hi
      have hget_k : Qw.verts[Q.verts.length]'(by rw [hlen_Qw]; omega) = P.verts[k] := by
        have hk_k : Q.verts.length < Qk.verts.length := by rw [hlen_Qk]; omega
        calc Qw.verts[Q.verts.length]'(by rw [hlen_Qw]; omega)
            = Qk.verts[Q.verts.length]'hk_k := by
              simp only [Qw, Trail.verts_snoc]; exact List.getElem_append_left hk_k
          _ = P.verts[k] := by simp [Qk, Trail.verts_snoc]
      have hget_w : Qw.verts[Q.verts.length + 1]'(by rw [hlen_Qw]; omega) = w := by
        simp [Qw, Trail.verts_snoc, hlen_Qk]
      have hQw_alt : IsAlternatingTrail M Qw := by
        rw [isAlternatingTrail_iff]
        refine ⟨htr_w, by simpa [Qw, Qk] using hQ_alt.inVert_mem_hatA, ?_, ?_⟩
        · intro i j hi hj hij heq
          rw [hlen_Qw] at hi hj
          have hj_not_w : j ≠ Q.verts.length + 1 := by
            rintro rfl
            rw [hget_w] at heq
            have hi_lt : i < Q.verts.length + 1 := by omega
            rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi_lt) with hiQ | rfl
            · rw [hget_Q i hiQ] at heq
              exact hw_not_Q (heq ▸ Trail.mem_vertSet_iff.mpr (List.getElem_mem hiQ))
            · rw [hget_k] at heq
              exact hw_ne_Pk heq.symm
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj_k | hj_eq
          · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj_k) with hjQ | rfl
            · have hiQ : i < Q.verts.length := hij.trans hjQ
              rw [hget_Q i hiQ, hget_Q j hjQ] at heq
              refine ⟨?_, by rw [hlen_Qw]; omega⟩
              rw [hget_Q i hiQ]
              exact (hQ_alt.repeatCond i j hiQ hjQ hij heq).1
            · have hiQ : i < Q.verts.length := hij
              rw [hget_Q i hiQ, hget_k] at heq
              refine ⟨?_, by rw [hlen_Qw]; omega⟩
              rw [hget_Q i hiQ, heq]
              exact mem_trailVertSet_iff.mpr ⟨P, hP, Trail.mem_vertSet_iff.mpr (List.getElem_mem _)⟩
          · exact (hj_not_w hj_eq).elim
        · intro i hi0 hi' hvP hfwd
          rw [hlen_Qw] at hi'
          by_cases hi_k : i = Q.verts.length
          · subst hi_k
            have him1 : Q.verts.length - 1 < Q.verts.length := by omega
            rw [hget_Q (Q.verts.length - 1) him1, hget_k] at hfwd
            have hter_get : Q.verts[Q.verts.length - 1]'him1 = Q.terVert :=
              (Trail.terVert_eq_getLast_idx Q).symm
            rw [hter_get, hQ_ter_k1] at hfwd
            exact (hnot_D_k hfwd.2).elim
          · by_cases hi_lastQ : i = Q.verts.length - 1
            · have hiQ : i < Q.verts.length := by omega
              have hi_k1 : i + 1 = Q.verts.length := by omega
              have hq1 : Qw.verts[i]'(by rw [hlen_Qw]; omega) = P.verts[k + 1]'hk1_lt := by
                rw [hget_Q i hiQ, ← hQ_ter_k1, Trail.terVert_eq_getLast_idx]
                congr 1
              have hq2 : Qw.verts[i + 1]'(by rw [hlen_Qw]; omega) = P.verts[k] := by
                calc Qw.verts[i + 1]'(by rw [hlen_Qw]; omega)
                    = Qw.verts[Q.verts.length]'(by rw [hlen_Qw]; omega) := by congr 1
                  _ = P.verts[k] := hget_k
              rw [hq1, hq2]
              exact (M.revDigraph_backward_iff (P.verts[k + 1]'hk1_lt) P.verts[k]).mpr harc_k_trail
            · have hi1Q : i + 1 < Q.verts.length := by omega
              have hiQ : i < Q.verts.length := by omega
              have him1Q : i - 1 < Q.verts.length := by omega
              rw [hget_Q (i - 1) him1Q, hget_Q i hiQ] at hfwd
              rw [hget_Q i hiQ] at hvP
              rw [hget_Q i hiQ, hget_Q (i + 1) hi1Q]
              exact hQ_alt.goBackCond i hi0 hi1Q hvP hfwd
      refine ⟨w, hwU, Qw,
        ⟨hQw_alt, by rw [Trail.terVert_snoc]; exact M.unpopularSet_subset_hatB hwU⟩,
        by simpa [Qw, Qk] using hQ_in, Trail.terVert_snoc Qk w, ?_⟩
      intro x hxQw
      rw [Trail.vertSet_snoc, Set.mem_insert_iff] at hxQw
      rcases hxQw with rfl | hxQk
      · exact Or.inr rfl
      · rw [Trail.vertSet_snoc, Set.mem_insert_iff] at hxQk
        rcases hxQk with rfl | hxQ
        · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr
            ⟨P, ⟨hP, T.terVert, hterP, T.terVert_mem_vertSet⟩,
              Trail.mem_vertSet_iff.mpr (List.getElem_mem _)⟩))
        · rcases hQ_vert hxQ with hxT0 | ⟨t, _, _, rfl⟩
          · exact Or.inl (Or.inl (Trail.vertSet_prefixUpTo_subset T r hxT0))
          · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr
              ⟨P, ⟨hP, T.terVert, hterP, T.terVert_mem_vertSet⟩,
                Trail.mem_vertSet_iff.mpr (List.getElem_mem _)⟩))
    let extOf : ↥𝒯' → Trail V := fun T ↦ (hex_ext T).choose_spec.2.choose
    have hext_spec : ∀ T : ↥𝒯',
        (hex_ext T).choose ∈ M.unpopularSet ∧
        IsAugmentingTrail M (extOf T) ∧
        (extOf T).inVert = T.1.inVert ∧
        (extOf T).terVert = (hex_ext T).choose ∧
        (extOf T).vertSet ⊆ T.1.vertSet ∪
          (⋃ P ∈ {P ∈ M.P | (P.vertSet ∩ T.1.vertSet).Nonempty}, P.vertSet) ∪
            {(hex_ext T).choose} := fun T ↦
      ⟨(hex_ext T).choose_spec.1, (hex_ext T).choose_spec.2.choose_spec⟩
    have hext_inj : Function.Injective extOf := by
      intro T₁ T₂ heq
      by_contra hne
      have hdisj_pair := h𝒯'_strong.areDisjoint T₁.2 T₂.2 (fun h ↦ hne (Subtype.ext h))
      have hin_eq : T₁.1.inVert = T₂.1.inVert := by
        rw [← (hext_spec T₁).2.2.1, heq, (hext_spec T₂).2.2.1]
      exact Set.disjoint_left.mp hdisj_pair T₁.1.inVert_mem_vertSet
        (hin_eq ▸ T₂.1.inVert_mem_vertSet)
    let 𝒯_ext := Set.range extOf
    have h𝒯_ext_card : #↥𝒯_ext = κ := by
      have h := Cardinal.mk_range_eq_of_injective hext_inj
      simp only [Cardinal.lift_id] at h
      rw [h𝒯'_card] at h
      exact h
    have h𝒯_ext_pw : 𝒯_ext.Pairwise fun R T ↦ Disjoint R.vertSet T.vertSet ∨
        ∃ v, R.vertSet ∩ T.vertSet = {v} ∧ R.terVert = v ∧ T.terVert = v := by
      rintro _ ⟨T₁, rfl⟩ _ ⟨T₂, rfl⟩ hne
      have hTne : T₁.1 ≠ T₂.1 := fun h ↦ hne (congrArg extOf (Subtype.ext h))
      have hstrong := h𝒯'_strong T₁.2 T₂.2 hTne
      let w₁ := (hex_ext T₁).choose
      let w₂ := (hex_ext T₂).choose
      have hw₁_hatB : w₁ ∈ M.hatB := M.unpopularSet_subset_hatB (hext_spec T₁).1
      have hw₂_hatB : w₂ ∈ M.hatB := M.unpopularSet_subset_hatB (hext_spec T₂).1
      have hter₁ : (extOf T₁).terVert = w₁ := (hext_spec T₁).2.2.2.1
      have hter₂ : (extOf T₂).terVert = w₂ := (hext_spec T₂).2.2.2.1
      have hw₁_disj : w₁ ∉ T₂.1.vertSet ∪
          (⋃ P ∈ {P ∈ M.P | (P.vertSet ∩ T₂.1.vertSet).Nonempty}, P.vertSet) := by
        rintro (hwT₂ | hwP₂)
        · rcases List.mem_iff_getElem.mp hwT₂ with ⟨i, hi, hiw⟩
          by_cases hil : i + 1 < T₂.1.verts.length
          · exact (h𝒯' T₂.1 T₂.2).1.notMem_hatB_of_lt_last hil (hiw ▸ hw₁_hatB)
          · have heq : T₂.1.verts.length - 1 = i := by omega
            have hter_w : T₂.1.terVert = w₁ := by
              rw [Trail.terVert_eq_getLast_idx]
              calc T₂.1.verts[T₂.1.verts.length - 1] = T₂.1.verts[i] := by congr 1
                _ = w₁ := hiw
            exact Set.disjoint_left.mp M.disjoint_hatB_trailVertSet hw₁_hatB
              (hter_w ▸ (h𝒯' T₂.1 T₂.2).2.1)
        · rcases Set.mem_iUnion₂.mp hwP₂ with ⟨P, ⟨hP, _⟩, hwP⟩
          exact Set.disjoint_left.mp M.disjoint_hatB_trailVertSet hw₁_hatB
            (mem_trailVertSet_iff.mpr ⟨P, hP, hwP⟩)
      have hw₂_disj : w₂ ∉ T₁.1.vertSet ∪
          (⋃ P ∈ {P ∈ M.P | (P.vertSet ∩ T₁.1.vertSet).Nonempty}, P.vertSet) := by
        rintro (hwT₁ | hwP₁)
        · rcases List.mem_iff_getElem.mp hwT₁ with ⟨i, hi, hiw⟩
          by_cases hil : i + 1 < T₁.1.verts.length
          · exact (h𝒯' T₁.1 T₁.2).1.notMem_hatB_of_lt_last hil (hiw ▸ hw₂_hatB)
          · have heq : T₁.1.verts.length - 1 = i := by omega
            have hter_w : T₁.1.terVert = w₂ := by
              rw [Trail.terVert_eq_getLast_idx]
              calc T₁.1.verts[T₁.1.verts.length - 1] = T₁.1.verts[i] := by congr 1
                _ = w₂ := hiw
            exact Set.disjoint_left.mp M.disjoint_hatB_trailVertSet hw₂_hatB
              (hter_w ▸ (h𝒯' T₁.1 T₁.2).2.1)
        · rcases Set.mem_iUnion₂.mp hwP₁ with ⟨P, ⟨hP, _⟩, hwP⟩
          exact Set.disjoint_left.mp M.disjoint_hatB_trailVertSet hw₂_hatB
            (mem_trailVertSet_iff.mpr ⟨P, hP, hwP⟩)
      have hinter_base : Disjoint
          (T₁.1.vertSet ∪ ⋃ P ∈ {P ∈ M.P | (P.vertSet ∩ T₁.1.vertSet).Nonempty}, P.vertSet)
          (T₂.1.vertSet ∪ ⋃ P ∈ {P ∈ M.P | (P.vertSet ∩ T₂.1.vertSet).Nonempty}, P.vertSet) := by
        rw [Set.disjoint_left]
        rintro x (hxT₁ | hxP₁) (hxT₂ | hxP₂)
        · exact Set.disjoint_left.mp hstrong.1 hxT₁ hxT₂
        · rcases Set.mem_iUnion₂.mp hxP₂ with ⟨P₂, ⟨hP₂, y, hyP₂, hyT₂⟩, hxP₂⟩
          exact hstrong.2 ⟨P₂, hP₂, ⟨x, hxT₁, hxP₂⟩, ⟨y, hyT₂, hyP₂⟩⟩
        · rcases Set.mem_iUnion₂.mp hxP₁ with ⟨P₁, ⟨hP₁, y, hyP₁, hyT₁⟩, hxP₁⟩
          exact hstrong.2 ⟨P₁, hP₁, ⟨y, hyT₁, hyP₁⟩, ⟨x, hxT₂, hxP₁⟩⟩
        · rcases Set.mem_iUnion₂.mp hxP₁ with ⟨P₁, ⟨hP₁, y₁, hy₁P, hy₁T⟩, hxP₁⟩
          rcases Set.mem_iUnion₂.mp hxP₂ with ⟨P₂, ⟨hP₂, y₂, hy₂P, hy₂T⟩, hxP₂⟩
          have hPeq : P₁ = P₂ := by
            by_contra hneP
            exact Set.disjoint_left.mp (M.isPartialLinkage.2 hP₁ hP₂ hneP) hxP₁ hxP₂
          subst hPeq
          exact hstrong.2 ⟨P₁, hP₁, ⟨y₁, hy₁T, hy₁P⟩, ⟨y₂, hy₂T, hy₂P⟩⟩
      by_cases hw : w₁ = w₂
      · right
        refine ⟨w₁, ?_, hter₁, hter₂.trans hw.symm⟩
        ext x
        constructor
        · rintro ⟨hx₁, hx₂⟩
          rcases (hext_spec T₁).2.2.2.2 hx₁ with hxB₁ | rfl
          · rcases (hext_spec T₂).2.2.2.2 hx₂ with hxB₂ | rfl
            · exact (Set.disjoint_left.mp hinter_base hxB₁ hxB₂).elim
            · exact (hw₂_disj hxB₁).elim
          · exact Set.mem_singleton w₁
        · rintro rfl
          exact ⟨hter₁ ▸ (extOf T₁).terVert_mem_vertSet,
            (hw ▸ hter₂) ▸ (extOf T₂).terVert_mem_vertSet⟩
      · left
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        rcases (hext_spec T₁).2.2.2.2 hx₁ with hxB₁ | rfl
        · rcases (hext_spec T₂).2.2.2.2 hx₂ with hxB₂ | rfl
          · exact Set.disjoint_left.mp hinter_base hxB₁ hxB₂
          · exact hw₂_disj hxB₁
        · rcases (hext_spec T₂).2.2.2.2 hx₂ with hxB₂ | hxW₂
          · exact hw₁_disj hxB₂
          · exact hw hxW₂
    exact no_lot_trail_to_Un M
      (congrArg (fun S : Set V ↦ (#↥S : Cardinal.{u})) (iterWeb_hatA L n).symm)
      hreg hno_i 𝒯_ext h𝒯_ext_card
      (by rintro _ ⟨T, rfl⟩; exact (hext_spec T).2.1)
      (by rintro v ⟨_, ⟨T, rfl⟩, rfl⟩; rw [(hext_spec T).2.2.2.1]; exact (hext_spec T).1)
      h𝒯_ext_pw
  have hmain : ∀ n : ℕ,
      ¬ ∃ 𝒯 : Set (Trail V), #↥𝒯 = κ ∧ AreDisjoint 𝒯 ∧
        ∀ T ∈ 𝒯, IsAugmentingTrail (iterWeb L n) T := by
    intro n
    induction n with
    | zero =>
      rintro ⟨𝒯, hcard, hdisj, h𝒯⟩
      have hsub : terSet 𝒯 ⊆ L.hatB := by
        rintro v ⟨T, hT, rfl⟩
        exact (h𝒯 T hT).2
      have hle : κ ≤ #↥L.hatB := by
        calc
          κ = #↥𝒯 := hcard.symm
          _ = #(↥(terSet 𝒯)) := hdisj.card_terSet_eq.symm
          _ ≤ #↥L.hatB := Cardinal.mk_le_mk_of_subset hsub
      exact hBA.not_ge hle
    | succ n ih =>
      have hno_ii := hstep_ii n ih
      rintro ⟨𝒯, hcard, hdisj, h𝒯⟩
      let M := iterWeb L n
      let M' := iterWeb L (n + 1)
      let 𝒯_old := {T ∈ 𝒯 | IsAugmentingTrail M T}
      have h𝒯_old_lt : #↥𝒯_old < κ := by
        by_contra hge
        rw [not_lt] at hge
        obtain ⟨𝒯0, h𝒯0_sub, h𝒯0_card⟩ := Cardinal.le_mk_iff_exists_subset.mp hge
        exact ih ⟨𝒯0, h𝒯0_card, hdisj.mono (h𝒯0_sub.trans (Set.sep_subset _ _)),
          fun T hT ↦ (h𝒯0_sub hT).2⟩
      let 𝒯_diff := 𝒯 \ 𝒯_old
      have h𝒯_diff_card : #↥𝒯_diff = κ := by
        refine le_antisymm ((Cardinal.mk_le_mk_of_subset Set.sdiff_subset).trans_eq hcard) ?_
        by_contra hlt
        have hlt' : #↥𝒯_diff < κ := not_le.mp hlt
        have hunion : 𝒯 ⊆ 𝒯_old ∪ 𝒯_diff := fun T hT ↦ by
          by_cases ho : T ∈ 𝒯_old <;> [exact Or.inl ho; exact Or.inr ⟨hT, ho⟩]
        have hle := (Cardinal.mk_le_mk_of_subset hunion).trans (Cardinal.mk_union_le _ _)
        rw [hcard] at hle
        exact hle.not_gt (Cardinal.add_lt_of_lt hinf h𝒯_old_lt hlt')
      let 𝒯_notAlt := {T ∈ 𝒯_diff | ¬ IsAlternatingTrail M T}
      let 𝒯_Bdiff := {T ∈ 𝒯_diff | IsAlternatingTrail M T}
      have hnotAlt_or_Bdiff : #↥𝒯_notAlt = κ ∨ #↥𝒯_Bdiff = κ := by
        by_contra hboth
        push Not at hboth
        have h1lt : #↥𝒯_notAlt < κ :=
          lt_of_le_of_ne ((Cardinal.mk_le_mk_of_subset (Set.sep_subset _ _)).trans_eq h𝒯_diff_card)
            hboth.1
        have h2lt : #↥𝒯_Bdiff < κ :=
          lt_of_le_of_ne ((Cardinal.mk_le_mk_of_subset (Set.sep_subset _ _)).trans_eq h𝒯_diff_card)
            hboth.2
        have hunion : 𝒯_diff ⊆ 𝒯_notAlt ∪ 𝒯_Bdiff := fun T hT ↦ by
          by_cases ha : IsAlternatingTrail M T <;> [exact Or.inr ⟨hT, ha⟩; exact Or.inl ⟨hT, ha⟩]
        have hle := (Cardinal.mk_le_mk_of_subset hunion).trans (Cardinal.mk_union_le _ _)
        rw [h𝒯_diff_card] at hle
        exact hle.not_gt (Cardinal.add_lt_of_lt hinf h1lt h2lt)
      rcases hnotAlt_or_Bdiff with hna | hbd
      · have hmeet_Wn :
            ∀ T ∈ 𝒯_notAlt, ∃ i : ℕ, ∃ hi : i < T.verts.length, T.verts[i] ∈ Wn L n := by
          intro T hT
          by_contra hnoW
          push Not at hnoW
          have hsub : T.vertSet ∩ Wn L n ⊆ {T.terVert} := by
            rintro v ⟨hvT, hvW⟩
            rcases List.mem_iff_getElem.mp hvT with ⟨i, hi, hiv⟩
            exact (hnoW i hi (hiv ▸ hvW)).elim
          exact hT.2 (isAlternatingTrail_of_stepWeb_mem_subset (h𝒯 T hT.1.1).1 hsub)
        let prefOf : Trail V → Trail V := fun T ↦
          if hT : T ∈ 𝒯_notAlt then T.prefixUpTo (Nat.find (hmeet_Wn T hT)) else T
        have hpref_spec : ∀ T (hT : T ∈ 𝒯_notAlt),
            IsAlternatingTo M (Wn L n) (prefOf T) ∧
            (prefOf T).inVert = T.inVert ∧
            (prefOf T).vertSet ⊆ T.vertSet := by
          intro T hT
          dsimp only [prefOf]
          split_ifs
          set r := Nat.find (hmeet_Wn T hT)
          have hr_spec := Nat.find_spec (hmeet_Wn T hT)
          have hr_lt : r < T.verts.length := hr_spec.1
          have hr_W : T.verts[r] ∈ Wn L n := hr_spec.2
          have hr_min : ∀ j < r, ∀ hj : j < T.verts.length, T.verts[j] ∉ Wn L n := fun j hj hj_len ↦
            fun hmem ↦ Nat.find_min (hmeet_Wn T hT) hj ⟨hj_len, hmem⟩
          have hpref_M' : IsAlternatingTrail M' (T.prefixUpTo r) :=
            isAlternatingTrail_prefixUpTo_of_fresh (h𝒯 T hT.1.1).1 hr_lt fun i hi heq ↦
              hr_min i hi (hi.trans hr_lt) (heq ▸ hr_W)
          have hsub_W : (T.prefixUpTo r).vertSet ∩ Wn L n ⊆ {(T.prefixUpTo r).terVert} := by
            rintro v ⟨hv, hvW⟩
            rw [Trail.mem_vertSet_iff, Trail.verts_prefixUpTo, List.mem_take_iff_getElem] at hv
            rcases hv with ⟨i, hi, hiv⟩
            have hir : i ≤ r := by omega
            rcases hir.eq_or_lt with rfl | hlt
            · rw [Set.mem_singleton_iff, ← hiv, Trail.terVert_prefixUpTo T hr_lt]
            · exact (hr_min i hlt (hlt.trans hr_lt) (hiv ▸ hvW)).elim
          refine ⟨⟨isAlternatingTrail_of_stepWeb_mem_subset hpref_M' hsub_W, ?_⟩,
            T.inVert_prefixUpTo r, T.vertSet_prefixUpTo_subset r⟩
          rw [Trail.terVert_prefixUpTo T hr_lt]
          exact hr_W
        have hpref_inj : Set.InjOn prefOf 𝒯_notAlt := fun T₁ hT₁ T₂ hT₂ heq ↦ by
          by_contra hne
          have h1in : T₁.inVert ∈ (prefOf T₁).vertSet :=
            ((hpref_spec T₁ hT₁).2.1 ▸ (prefOf T₁).inVert_mem_vertSet)
          have h2in : T₂.inVert ∈ (prefOf T₂).vertSet :=
            ((hpref_spec T₂ hT₂).2.1 ▸ (prefOf T₂).inVert_mem_vertSet)
          have heq_in : T₁.inVert = T₂.inVert := by
            rw [← (hpref_spec T₁ hT₁).2.1, heq, (hpref_spec T₂ hT₂).2.1]
          exact Set.disjoint_left.mp (hdisj hT₁.1.1 hT₂.1.1 hne)
            T₁.inVert_mem_vertSet (heq_in ▸ T₂.inVert_mem_vertSet)
        refine hno_ii ⟨prefOf '' 𝒯_notAlt, ?_, ?_, ?_⟩
        · rw [Cardinal.mk_image_eq_of_injOn _ _ hpref_inj, hna]
        · rintro _ ⟨T₁, hT₁, rfl⟩ _ ⟨T₂, hT₂, rfl⟩ hne
          have hTne : T₁ ≠ T₂ := fun h ↦ hne (congrArg prefOf h)
          exact (hdisj hT₁.1.1 hT₂.1.1 hTne).mono
            (hpref_spec T₁ hT₁).2.2 (hpref_spec T₂ hT₂).2.2
        · rintro _ ⟨T, hT, rfl⟩
          exact (hpref_spec T hT).1
      · let 𝒯_W := {T ∈ 𝒯_Bdiff | T.terVert ∈ Wn L n}
        let 𝒯_out := {T ∈ 𝒯_Bdiff | T.terVert ∉ Wn L n}
        have hW_or_out : #↥𝒯_W = κ ∨ #↥𝒯_out = κ := by
          by_contra hboth
          push Not at hboth
          have h1lt : #↥𝒯_W < κ :=
            lt_of_le_of_ne ((Cardinal.mk_le_mk_of_subset (Set.sep_subset _ _)).trans_eq hbd) hboth.1
          have h2lt : #↥𝒯_out < κ :=
            lt_of_le_of_ne ((Cardinal.mk_le_mk_of_subset (Set.sep_subset _ _)).trans_eq hbd) hboth.2
          have hunion : 𝒯_Bdiff ⊆ 𝒯_W ∪ 𝒯_out := fun T hT ↦ by
            by_cases hw : T.terVert ∈ Wn L n <;> [exact Or.inl ⟨hT, hw⟩; exact Or.inr ⟨hT, hw⟩]
          have hle := (Cardinal.mk_le_mk_of_subset hunion).trans (Cardinal.mk_union_le _ _)
          rw [hbd] at hle
          exact hle.not_gt (Cardinal.add_lt_of_lt hinf h1lt h2lt)
        rcases hW_or_out with hW | hout
        · exact hno_ii ⟨𝒯_W, hW,
            hdisj.mono ((Set.sep_subset _ _).trans ((Set.sep_subset _ _).trans Set.sdiff_subset)),
            fun T hT ↦ ⟨hT.1.2, hT.2⟩⟩
        · have hter_Nin : ∀ T ∈ 𝒯_out,
              T.terVert ∈ strictInNeigh M.D M.unpopularSet ∧ T.terVert ∉ trailVertSet M.P := by
            intro T hT
            have haug' := h𝒯 T hT.1.1.1
            have hnot_M : T.terVert ∉ M.hatB := fun hB ↦ hT.1.1.2 ⟨hT.1.1.1, hT.1.2, hB⟩
            have hB' : T.terVert ∈ M'.B := haug'.2.1
            have hnotP' : T.terVert ∉ trailVertSet M'.P :=
              Set.disjoint_left.mp M'.disjoint_hatB_trailVertSet haug'.2
            have hnotP : T.terVert ∉ trailVertSet M.P := fun hP ↦ hT.2 ⟨hP, hnotP'⟩
            have hnotB : T.terVert ∉ M.B := fun hB ↦
              hnot_M ⟨hB, fun hP ↦ hnotP (terSet_subset_trailVertSet M.P hP)⟩
            rcases hB' with ⟨hB, _⟩ | hNin
            · exact (hnotB hB).elim
            · exact ⟨hNin, hnotP⟩
          have hex_out : ∀ T : ↥𝒯_out, ∃ w ∈ M.unpopularSet,
              IsAugmentingTrail M (T.1.snoc w) ∧ (T.1.snoc w).inVert = T.1.inVert ∧
              (T.1.snoc w).terVert = w ∧ (T.1.snoc w).vertSet ⊆ T.1.vertSet ∪ {w} := by
            rintro ⟨T, hT⟩
            obtain ⟨hNin, hnotP⟩ := hter_Nin T hT
            obtain ⟨w, hwU, haug_snoc, hter_snoc⟩ :=
              forward_extend_to_Un hT.1.2 hNin (Or.inr (Or.inl hnotP))
            refine ⟨w, hwU, haug_snoc, Trail.inVert_snoc T w, hter_snoc, ?_⟩
            rw [Trail.vertSet_snoc, Set.union_singleton]
          let extOut : ↥𝒯_out → Trail V := fun T ↦ T.1.snoc (hex_out T).choose
          have hextOut_inj : Function.Injective extOut := fun T₁ T₂ heq ↦ by
            by_contra hne
            have hin_eq : T₁.1.inVert = T₂.1.inVert := by
              simpa [extOut] using congrArg Trail.inVert heq
            exact Set.disjoint_left.mp (hdisj T₁.2.1.1.1 T₂.2.1.1.1 (fun h ↦ hne (Subtype.ext h)))
              T₁.1.inVert_mem_vertSet (hin_eq ▸ T₂.1.inVert_mem_vertSet)
          let 𝒯_ext := Set.range extOut
          have h𝒯_ext_card : #↥𝒯_ext = κ := by
            have := Cardinal.mk_range_eq_of_injective hextOut_inj
            simp only [Cardinal.lift_id] at this
            rw [hout] at this
            exact this
          have h𝒯_ext_pw : 𝒯_ext.Pairwise fun R T ↦ Disjoint R.vertSet T.vertSet ∨
              ∃ v, R.vertSet ∩ T.vertSet = {v} ∧ R.terVert = v ∧ T.terVert = v := by
            rintro _ ⟨T₁, rfl⟩ _ ⟨T₂, rfl⟩ hne
            have hTne : T₁.1 ≠ T₂.1 := fun h ↦ hne (congrArg extOut (Subtype.ext h))
            have hdisj12 := hdisj T₁.2.1.1.1 T₂.2.1.1.1 hTne
            let w₁ := (hex_out T₁).choose
            let w₂ := (hex_out T₂).choose
            have hext₁ : extOut T₁ = T₁.1.snoc w₁ := rfl
            have hext₂ : extOut T₂ = T₂.1.snoc w₂ := rfl
            have hw₁_not_T₂ : w₁ ∉ T₂.1.vertSet := fun hw ↦ by
              rcases List.mem_iff_getElem.mp hw with ⟨i, hi, hiw⟩
              by_cases hil : i + 1 < T₂.1.verts.length
              · exact T₂.2.1.2.notMem_hatB_of_lt_last hil
                  (hiw ▸ M.unpopularSet_subset_hatB (hex_out T₁).choose_spec.1)
              · have heq : T₂.1.verts.length - 1 = i := by omega
                have hter_w : T₂.1.terVert = w₁ := by
                  rw [Trail.terVert_eq_getLast_idx]
                  calc
                    T₂.1.verts[T₂.1.verts.length - 1] = T₂.1.verts[i] := by congr 1
                    _ = w₁ := hiw
                exact (hter_Nin T₂.1 T₂.2).1.1 (hter_w ▸ (hex_out T₁).choose_spec.1)
            have hw₂_not_T₁ : w₂ ∉ T₁.1.vertSet := fun hw ↦ by
              rcases List.mem_iff_getElem.mp hw with ⟨i, hi, hiw⟩
              by_cases hil : i + 1 < T₁.1.verts.length
              · exact T₁.2.1.2.notMem_hatB_of_lt_last hil
                  (hiw ▸ M.unpopularSet_subset_hatB (hex_out T₂).choose_spec.1)
              · have heq : T₁.1.verts.length - 1 = i := by omega
                have hter_w : T₁.1.terVert = w₂ := by
                  rw [Trail.terVert_eq_getLast_idx]
                  calc
                    T₁.1.verts[T₁.1.verts.length - 1] = T₁.1.verts[i] := by congr 1
                    _ = w₂ := hiw
                exact (hter_Nin T₁.1 T₁.2).1.1 (hter_w ▸ (hex_out T₂).choose_spec.1)
            rw [hext₁, hext₂]
            by_cases hw : w₁ = w₂
            · right
              refine ⟨w₁, ?_, Trail.terVert_snoc _ _, (Trail.terVert_snoc _ _).trans hw.symm⟩
              ext x
              simp only [Trail.vertSet_snoc, Set.mem_inter_iff, Set.mem_insert_iff,
                Set.mem_singleton_iff]
              constructor
              · rintro ⟨hx₁, hx₂⟩
                rcases hx₁ with rfl | hx₁
                · rfl
                · rcases hx₂ with rfl | hx₂
                  · exact hw.symm
                  · exact (Set.disjoint_left.mp hdisj12 hx₁ hx₂).elim
              · rintro rfl
                exact ⟨Or.inl rfl, Or.inl hw⟩
            · left
              rw [Set.disjoint_left]
              intro x hx₁ hx₂
              simp only [Trail.vertSet_snoc, Set.mem_insert_iff] at hx₁ hx₂
              rcases hx₁ with hxw1 | hx₁ <;> rcases hx₂ with hxw2 | hx₂
              · exact hw (hxw1.symm.trans hxw2)
              · exact hw₁_not_T₂ (hxw1 ▸ hx₂)
              · exact hw₂_not_T₁ (hxw2 ▸ hx₁)
              · exact Set.disjoint_left.mp hdisj12 hx₁ hx₂
          exact no_lot_trail_to_Un M
            (congrArg (fun S : Set V ↦ (#↥S : Cardinal.{u})) (iterWeb_hatA L n).symm)
            hreg ih 𝒯_ext h𝒯_ext_card
            (by rintro _ ⟨T, rfl⟩; exact (hex_out T).choose_spec.2.1)
            (by rintro v ⟨_, ⟨T, rfl⟩, rfl⟩
                rw [Trail.terVert_snoc]; exact (hex_out T).choose_spec.1)
            h𝒯_ext_pw
  intro n
  have h1n := hmain n
  exact ⟨h1n, hstep_ii n h1n⟩

/-- `#↥((iterWeb L n).hatB ∩ L.hatA) < #↥L.hatA` for every $n < \omega$ when `#↥L.hatA` is regular
and `#↥L.hatB < #↥L.hatA` (`arXiv:2410.19583v2`, Section 3.2, `cor: few arrives to A`). -/
theorem card_hatB_inter_hatA_lt (L : PartiallyLinkedWeb V)
    (hreg : (#↥L.hatA).IsRegular) (hBA : #↥L.hatB < #↥L.hatA)
    (n : ℕ) :
    #(↥((iterWeb L n).hatB ∩ L.hatA)) < #↥L.hatA := by
  by_contra hge
  rw [not_lt] at hge
  obtain ⟨S, hS_sub, hS_card⟩ := Cardinal.le_mk_iff_exists_subset.mp hge
  let 𝒯 : Set (Trail V) := Trail.trivial '' S
  have hno := (iterWeb_key_no_kappa L hreg hBA n).1
  refine hno ⟨𝒯, ?_, ?_, ?_⟩
  · rw [Cardinal.mk_image_eq_of_injOn _ _ (fun _ _ _ _ h ↦ Trail.trivial_inj.mp h), hS_card]
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
    simp only [Trail.vertSet_trivial, Set.disjoint_singleton]
    exact fun heq ↦ hne (congrArg Trail.trivial heq)
  · rintro _ ⟨v, hv, rfl⟩
    have hv' := hS_sub hv
    exact isAugmentingTrail_trivial_iff.mpr ⟨(iterWeb_hatA L n).symm ▸ hv'.2, hv'.1⟩

/-- If `v ∈ (iterWeb L n).popularSet` and `𝒯` is a `v`-joint `#↥L.hatA`-set of
`(iterWeb L n)`-augmenting trails, then strictly fewer than `#↥L.hatA` trails in `𝒯` fail to be
`(iterWeb L (n + 1))`-augmenting (`arXiv:2410.19583v2`, Section 3.2, `cor: less than k lose`). -/
theorem card_lose_augmenting_lt (L : PartiallyLinkedWeb V)
    (hreg : (#↥L.hatA).IsRegular) (hBA : #↥L.hatB < #↥L.hatA)
    (n : ℕ) {v : V} (hvO : v ∈ (iterWeb L n).popularSet)
    {𝒯 : Set (Trail V)} (hcard : #↥𝒯 = #↥L.hatA)
    (haug : ∀ T ∈ 𝒯, IsAugmentingTrail (iterWeb L n) T) (hjoint : IsVJoint v 𝒯) :
    #(↥{T ∈ 𝒯 | ¬ IsAugmentingTrail (iterWeb L (n + 1)) T}) < #↥L.hatA := by
  classical
  let M := iterWeb L n
  let M' := iterWeb L (n + 1)
  let κ : Cardinal.{u} := #↥L.hatA
  have hinf : ℵ₀ ≤ κ := hreg.aleph0_le
  let 𝒯' := {T ∈ 𝒯 | ¬ IsAugmentingTrail M' T}
  by_contra hge
  rw [not_lt] at hge
  have h𝒯'_card : #↥𝒯' = κ :=
    le_antisymm ((Cardinal.mk_le_mk_of_subset (Set.sep_subset _ _)).trans_eq hcard) hge
  have hv_notU : v ∉ M.unpopularSet := fun hU ↦
    hU.2 ⟨hvO.1, 𝒯, by simpa [M, iterWeb_hatA] using hcard, haug, hjoint⟩
  have hv_notW : v ∉ Wn L n := fun hW ↦
    Set.disjoint_left.mp M.disjoint_hatB_trailVertSet hvO.1 hW.1
  have hv_notNin : v ∉ strictInNeigh M.D M.unpopularSet := fun ⟨_, w, _, hadj⟩ ↦
    M.no_out_B hvO.1.1 hadj
  have hex_stop : ∀ T ∈ 𝒯', ∃ i : ℕ, stopPred M T i := fun T hT ↦
    exists_stopPred_of_not_augmenting_stepWeb (haug T hT.1) hT.2
      (fun hU ↦ hv_notU ((hjoint.1 T hT.1) ▸ hU))
  let prefOf : Trail V → Trail V := fun T ↦
    if hT : T ∈ 𝒯' then T.prefixUpTo (Nat.find (hex_stop T hT)) else T
  have hpref_spec : ∀ T (hT : T ∈ 𝒯'),
      (prefOf T).inVert = T.inVert ∧
      (prefOf T).vertSet ⊆ T.vertSet ∧
      v ∉ (prefOf T).vertSet ∧
      Nat.find (hex_stop T hT) + 1 < T.verts.length ∧
      ((T.verts[Nat.find (hex_stop T hT)]'(Nat.find_spec (hex_stop T hT)).1 ∈ Wn L n ∧
          IsAlternatingTo M (Wn L n) (prefOf T)) ∨
        (T.verts[Nat.find (hex_stop T hT)]'(Nat.find_spec (hex_stop T hT)).1 ∈
            strictInNeigh M.D M.unpopularSet ∧
          (Nat.find (hex_stop T hT) = 0 ∨
            T.verts[Nat.find (hex_stop T hT)]'(Nat.find_spec (hex_stop T hT)).1 ∉
              trailVertSet M.P ∨
            ¬ M.D.Adj (T.verts[Nat.find (hex_stop T hT) - 1]'
                (Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (Nat.find_spec (hex_stop T hT)).1))
              (T.verts[Nat.find (hex_stop T hT)]'(Nat.find_spec (hex_stop T hT)).1)))) := by
    intro T hT
    dsimp only [prefOf]
    split_ifs
    set r := Nat.find (hex_stop T hT)
    have hr_spec := Nat.find_spec (hex_stop T hT)
    rcases hr_spec with ⟨hr_lt, hcond⟩
    have hr_not_last : r + 1 < T.verts.length := by
      by_contra hge_l
      have hr_last : T.verts.length - 1 = r := by omega
      have hTr : T.verts[r] = v := by
        rw [← (hjoint.1 T hT.1), Trail.terVert_eq_getLast_idx]
        congr 1; exact hr_last.symm
      rcases hcond with hW | ⟨hNin, _⟩
      · exact hv_notW (hTr ▸ hW)
      · exact hv_notNin (hTr ▸ hNin)
    have hv_not_pref : v ∉ (T.prefixUpTo r).vertSet := by
      intro hv_in
      rw [Trail.mem_vertSet_iff, Trail.verts_prefixUpTo, List.mem_take_iff_getElem] at hv_in
      rcases hv_in with ⟨i, hi, hiv⟩
      have hir : i ≤ r := by omega
      have hterT : T.verts[i]'(by omega) = T.terVert := hiv.trans (hjoint.1 T hT.1).symm
      exact (haug T hT.1).1.terVert_not_repeated (by omega : i + 1 < T.verts.length) hterT
    refine ⟨T.inVert_prefixUpTo r, T.vertSet_prefixUpTo_subset r, hv_not_pref, hr_not_last, ?_⟩
    rcases hcond with hW | ⟨hNin, hrest⟩
    · left
      refine ⟨hW, ?_, ?_⟩
      · refine isAlternatingTrail_prefixUpTo_of_fresh (haug T hT.1).1 hr_lt fun i hi heq ↦ ?_
        exact Nat.find_min (hex_stop T hT) hi ⟨hi.trans hr_lt, Or.inl (heq ▸ hW)⟩
      · rw [Trail.terVert_prefixUpTo T hr_lt]; exact hW
    · right
      exact ⟨hNin, hrest⟩
  have hpref_disj : AreDisjoint (prefOf '' 𝒯') := by
    rintro _ ⟨T₁, hT₁, rfl⟩ _ ⟨T₂, hT₂, rfl⟩ hne
    have hTne : T₁ ≠ T₂ := fun h ↦ hne (congrArg prefOf h)
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hmem : x ∈ T₁.vertSet ∩ T₂.vertSet :=
      ⟨(hpref_spec T₁ hT₁).2.1 hx₁, (hpref_spec T₂ hT₂).2.1 hx₂⟩
    rw [hjoint.2 hT₁.1 hT₂.1 hTne, Set.mem_singleton_iff] at hmem
    exact (hpref_spec T₁ hT₁).2.2.1 (hmem ▸ hx₁)
  have hpref_inj : Set.InjOn prefOf 𝒯' := fun T₁ hT₁ T₂ hT₂ heq ↦ by
    by_contra hne
    have heq_in : T₁.inVert = T₂.inVert := by
      rw [← (hpref_spec T₁ hT₁).1, heq, (hpref_spec T₂ hT₂).1]
    have hmem : T₁.inVert ∈ T₁.vertSet ∩ T₂.vertSet :=
      ⟨T₁.inVert_mem_vertSet, heq_in ▸ T₂.inVert_mem_vertSet⟩
    rw [hjoint.2 hT₁.1 hT₂.1 hne, Set.mem_singleton_iff] at hmem
    exact (hpref_spec T₁ hT₁).2.2.1
      (hmem ▸ (hpref_spec T₁ hT₁).1 ▸ (prefOf T₁).inVert_mem_vertSet)
  let 𝒯_W := {T ∈ 𝒯' | (prefOf T).terVert ∈ Wn L n}
  let 𝒯_Nin := {T ∈ 𝒯' | (prefOf T).terVert ∉ Wn L n}
  have hW_or_Nin : #↥𝒯_W = κ ∨ #↥𝒯_Nin = κ := by
    by_contra hboth
    push Not at hboth
    have h1lt : #↥𝒯_W < κ :=
      lt_of_le_of_ne ((Cardinal.mk_le_mk_of_subset (Set.sep_subset _ _)).trans_eq h𝒯'_card) hboth.1
    have h2lt : #↥𝒯_Nin < κ :=
      lt_of_le_of_ne ((Cardinal.mk_le_mk_of_subset (Set.sep_subset _ _)).trans_eq h𝒯'_card) hboth.2
    have hunion : 𝒯' ⊆ 𝒯_W ∪ 𝒯_Nin := fun T hT ↦ by
      by_cases hw : (prefOf T).terVert ∈ Wn L n <;> [exact Or.inl ⟨hT, hw⟩; exact Or.inr ⟨hT, hw⟩]
    have hle := (Cardinal.mk_le_mk_of_subset hunion).trans (Cardinal.mk_union_le _ _)
    rw [h𝒯'_card] at hle
    exact hle.not_gt (Cardinal.add_lt_of_lt hinf h1lt h2lt)
  rcases hW_or_Nin with hW | hNin
  · refine (iterWeb_key_no_kappa L hreg hBA n).2 ⟨prefOf '' 𝒯_W, ?_, ?_, ?_⟩
    · rw [Cardinal.mk_image_eq_of_injOn _ _ (hpref_inj.mono (Set.sep_subset _ _)), hW]
    · exact hpref_disj.mono (Set.image_mono (Set.sep_subset _ _))
    · rintro _ ⟨T, hT, rfl⟩
      have hter_eq : (prefOf T).terVert =
          T.verts[Nat.find (hex_stop T hT.1)]'(Nat.find_spec (hex_stop T hT.1)).1 := by
        dsimp only [prefOf]
        split_ifs with hmem
        · exact Trail.terVert_prefixUpTo T (Nat.find_spec (hex_stop T hmem)).1
        · exact (hmem hT.1).elim
      have hW_r : T.verts[Nat.find (hex_stop T hT.1)]'(Nat.find_spec (hex_stop T hT.1)).1 ∈
          Wn L n := hter_eq ▸ hT.2
      refine ⟨?_, hT.2⟩
      dsimp only [prefOf]
      split_ifs with hmem
      · have hfind : Nat.find (hex_stop T hmem) < T.verts.length :=
          (Nat.find_spec (hex_stop T hmem)).1
        have hW_r' : T.verts[Nat.find (hex_stop T hmem)]'hfind ∈ Wn L n := by
          convert hW_r
        exact isAlternatingTrail_prefixUpTo_of_fresh (haug T hT.1.1).1 hfind fun i hi heq ↦
          Nat.find_min (hex_stop T hmem) hi ⟨hi.trans hfind, Or.inl (heq ▸ hW_r')⟩
      · exact (hmem hT.1).elim
  · have hex_ext : ∀ T : ↥𝒯_Nin, ∃ w ∈ M.unpopularSet,
        IsAugmentingTrail M ((prefOf T.1).snoc w) ∧
        ((prefOf T.1).snoc w).inVert = (prefOf T.1).inVert ∧
        ((prefOf T.1).snoc w).terVert = w := by
      rintro ⟨T, hT⟩
      have hter_eq : (prefOf T).terVert =
          T.verts[Nat.find (hex_stop T hT.1)]'(Nat.find_spec (hex_stop T hT.1)).1 := by
        dsimp only [prefOf]
        split_ifs with hmem
        · exact Trail.terVert_prefixUpTo T (Nat.find_spec (hex_stop T hmem)).1
        · exact (hmem hT.1).elim
      have hsp := (hpref_spec T hT.1).2.2.2.2.resolve_left (fun hW ↦ hT.2 (hter_eq ▸ hW.1))
      have hr_not_last := (hpref_spec T hT.1).2.2.2.1
      obtain ⟨w, hwU, haug_snoc, hter_snoc⟩ :=
        isAugmentingTrail_prefixUpTo_snoc_forward (haug T hT.1.1).1 hr_not_last hsp.1 hsp.2
      have hpref_eq : prefOf T = T.prefixUpTo (Nat.find (hex_stop T hT.1)) := by
        dsimp only [prefOf]
        split_ifs with hmem
        · rfl
        · exact (hmem hT.1).elim
      rw [← hpref_eq] at haug_snoc hter_snoc
      exact ⟨w, hwU, haug_snoc, Trail.inVert_snoc _ _, hter_snoc⟩
    let extOf : ↥𝒯_Nin → Trail V := fun T ↦ (prefOf T.1).snoc (hex_ext T).choose
    have hext_inj : Function.Injective extOf := fun T₁ T₂ heq ↦ by
      by_contra hne
      have hin_eq : (prefOf T₁.1).inVert = (prefOf T₂.1).inVert := by
        simpa [extOf] using congrArg Trail.inVert heq
      exact Set.disjoint_left.mp
        (hpref_disj (Set.mem_image_of_mem prefOf T₁.2.1) (Set.mem_image_of_mem prefOf T₂.2.1)
          (fun h ↦ hne (Subtype.ext (hpref_inj T₁.2.1 T₂.2.1 h))))
        (prefOf T₁.1).inVert_mem_vertSet (hin_eq ▸ (prefOf T₂.1).inVert_mem_vertSet)
    let 𝒯_ext := Set.range extOf
    have h𝒯_ext_card : #↥𝒯_ext = κ := by
      have := Cardinal.mk_range_eq_of_injective hext_inj
      simp only [Cardinal.lift_id] at this
      rw [hNin] at this
      exact this
    have h𝒯_ext_pw : 𝒯_ext.Pairwise fun R T ↦ Disjoint R.vertSet T.vertSet ∨
        ∃ v, R.vertSet ∩ T.vertSet = {v} ∧ R.terVert = v ∧ T.terVert = v := by
      rintro _ ⟨T₁, rfl⟩ _ ⟨T₂, rfl⟩ hne
      have hTne : T₁.1 ≠ T₂.1 := fun h ↦ hne (congrArg extOf (Subtype.ext h))
      have hdisj12 := hpref_disj (Set.mem_image_of_mem prefOf T₁.2.1)
        (Set.mem_image_of_mem prefOf T₂.2.1) (fun h ↦ hTne (hpref_inj T₁.2.1 T₂.2.1 h))
      let w₁ := (hex_ext T₁).choose
      let w₂ := (hex_ext T₂).choose
      have hext₁ : extOf T₁ = (prefOf T₁.1).snoc w₁ := rfl
      have hext₂ : extOf T₂ = (prefOf T₂.1).snoc w₂ := rfl
      have hw₁_not_P₂ : w₁ ∉ (prefOf T₂.1).vertSet := fun hw ↦ by
        rcases List.mem_iff_getElem.mp hw with ⟨i, hi, hiw⟩
        by_cases hil : i + 1 < (prefOf T₂.1).verts.length
        · have hsub := (hpref_spec T₂.1 T₂.2.1).2.1
          have hwT₂ : w₁ ∈ T₂.1.vertSet :=
            hsub (hiw ▸ Trail.mem_vertSet_iff.mpr (List.getElem_mem hi))
          rcases List.mem_iff_getElem.mp hwT₂ with ⟨j, hj, hjw⟩
          by_cases hjl : j + 1 < T₂.1.verts.length
          · exact (haug T₂.1 T₂.2.1.1).1.notMem_hatB_of_lt_last hjl
              (hjw ▸ M.unpopularSet_subset_hatB (hex_ext T₁).choose_spec.1)
          · have heq : T₂.1.verts.length - 1 = j := by omega
            have hter_w : T₂.1.terVert = w₁ := by
              rw [Trail.terVert_eq_getLast_idx]
              calc T₂.1.verts[T₂.1.verts.length - 1] = T₂.1.verts[j] := by congr 1
                _ = w₁ := hjw
            exact (hpref_spec T₂.1 T₂.2.1).2.2.1
              ((hjoint.1 T₂.1 T₂.2.1.1 ▸ hter_w) ▸
                (hiw ▸ Trail.mem_vertSet_iff.mpr (List.getElem_mem hi)))
        · have heq : (prefOf T₂.1).verts.length - 1 = i := by omega
          have hter_w : (prefOf T₂.1).terVert = w₁ := by
            rw [Trail.terVert_eq_getLast_idx]
            calc
              (prefOf T₂.1).verts[(prefOf T₂.1).verts.length - 1] = (prefOf T₂.1).verts[i] := by
                congr 1
              _ = w₁ := hiw
          have hter_eq : (prefOf T₂.1).terVert =
              T₂.1.verts[Nat.find (hex_stop T₂.1 T₂.2.1)]'
                (Nat.find_spec (hex_stop T₂.1 T₂.2.1)).1 := by
            dsimp only [prefOf]
            split_ifs with hmem
            · exact Trail.terVert_prefixUpTo T₂.1 (Nat.find_spec (hex_stop T₂.1 hmem)).1
            · exact (hmem T₂.2.1).elim
          have hsp₂ := (hpref_spec T₂.1 T₂.2.1).2.2.2.2.resolve_left
            (fun hW ↦ T₂.2.2 (hter_eq ▸ hW.1))
          exact hsp₂.1.1 (hter_eq ▸ (hter_w ▸ (hex_ext T₁).choose_spec.1))
      have hw₂_not_P₁ : w₂ ∉ (prefOf T₁.1).vertSet := fun hw ↦ by
        rcases List.mem_iff_getElem.mp hw with ⟨i, hi, hiw⟩
        have hsub := (hpref_spec T₁.1 T₁.2.1).2.1
        have hwT₁ : w₂ ∈ T₁.1.vertSet :=
          hsub (hiw ▸ Trail.mem_vertSet_iff.mpr (List.getElem_mem hi))
        rcases List.mem_iff_getElem.mp hwT₁ with ⟨j, hj, hjw⟩
        by_cases hjl : j + 1 < T₁.1.verts.length
        · exact (haug T₁.1 T₁.2.1.1).1.notMem_hatB_of_lt_last hjl
            (hjw ▸ M.unpopularSet_subset_hatB (hex_ext T₂).choose_spec.1)
        · have heq : T₁.1.verts.length - 1 = j := by omega
          have hter_w : T₁.1.terVert = w₂ := by
            rw [Trail.terVert_eq_getLast_idx]
            calc T₁.1.verts[T₁.1.verts.length - 1] = T₁.1.verts[j] := by congr 1
              _ = w₂ := hjw
          exact (hpref_spec T₁.1 T₁.2.1).2.2.1
            ((hjoint.1 T₁.1 T₁.2.1.1 ▸ hter_w) ▸
              (hiw ▸ Trail.mem_vertSet_iff.mpr (List.getElem_mem hi)))
      rw [hext₁, hext₂]
      by_cases hw : w₁ = w₂
      · right
        refine ⟨w₁, ?_, Trail.terVert_snoc _ _, (Trail.terVert_snoc _ _).trans hw.symm⟩
        ext x
        simp only [Trail.vertSet_snoc, Set.mem_inter_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨hx₁, hx₂⟩
          rcases hx₁ with rfl | hx₁
          · rfl
          · rcases hx₂ with rfl | hx₂
            · exact hw.symm
            · exact (Set.disjoint_left.mp hdisj12 hx₁ hx₂).elim
        · rintro rfl
          exact ⟨Or.inl rfl, Or.inl hw⟩
      · left
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        simp only [Trail.vertSet_snoc, Set.mem_insert_iff] at hx₁ hx₂
        rcases hx₁ with hxw1 | hx₁ <;> rcases hx₂ with hxw2 | hx₂
        · exact hw (hxw1.symm.trans hxw2)
        · exact hw₁_not_P₂ (hxw1 ▸ hx₂)
        · exact hw₂_not_P₁ (hxw2 ▸ hx₁)
        · exact Set.disjoint_left.mp hdisj12 hx₁ hx₂
    exact no_lot_trail_to_Un M
      (congrArg (fun S : Set V ↦ (#↥S : Cardinal.{u})) (iterWeb_hatA L n).symm) hreg
      (iterWeb_key_no_kappa L hreg hBA n).1
      𝒯_ext h𝒯_ext_card
      (by rintro _ ⟨T, rfl⟩; exact (hex_ext T).choose_spec.2.1)
      (by rintro u ⟨_, ⟨T, rfl⟩, rfl⟩
          rw [Trail.terVert_snoc]; exact (hex_ext T).choose_spec.1)
      h𝒯_ext_pw

/-- `(iterWeb L n).popularSet ⊆ (iterWeb L (n + 1)).popularSet` for every $n < \omega$ when
`#↥L.hatA` is regular and `#↥L.hatB < #↥L.hatA`
(`arXiv:2410.19583v2`, Section 3.2, `cor: On grows`). -/
theorem popularSet_mono (L : PartiallyLinkedWeb V)
    (hreg : (#↥L.hatA).IsRegular) (hBA : #↥L.hatB < #↥L.hatA)
    (n : ℕ) :
    (iterWeb L n).popularSet ⊆ (iterWeb L (n + 1)).popularSet := by
  intro v hvO
  rcases hvO with ⟨hvB, 𝒯, hcard, haug, hjoint⟩
  let M := iterWeb L n
  let M' := iterWeb L (n + 1)
  have hinf : ℵ₀ ≤ #↥L.hatA := hreg.aleph0_le
  have hv_notU : v ∉ M.unpopularSet := fun hU ↦ hU.2 ⟨hvB, 𝒯, hcard, haug, hjoint⟩
  have hv_B' : v ∈ M'.hatB := by
    refine ⟨Or.inl ⟨hvB.1, fun ⟨hU, _⟩ ↦ hv_notU hU⟩, fun hvP' ↦ ?_⟩
    exact Set.disjoint_left.mp M.disjoint_hatB_trailVertSet hvB
      (trailVertSet_stepWeb_subset M (terSet_subset_trailVertSet M'.P hvP'))
  refine ⟨hv_B', ?_⟩
  let 𝒯' := {T ∈ 𝒯 | ¬ IsAugmentingTrail M' T}
  let 𝒯_keep := 𝒯 \ 𝒯'
  have hcardL : #↥𝒯 = #↥L.hatA := by simpa [iterWeb_hatA] using hcard
  have hlose_lt := card_lose_augmenting_lt L hreg hBA n ⟨hvB, 𝒯, hcard, haug, hjoint⟩
    hcardL haug hjoint
  have hkeep_card : #↥𝒯_keep = #↥L.hatA := by
    refine le_antisymm ((Cardinal.mk_le_mk_of_subset Set.sdiff_subset).trans_eq hcardL) ?_
    by_contra hlt
    have hlt' : #↥𝒯_keep < #↥L.hatA := not_le.mp hlt
    have hunion : 𝒯 ⊆ 𝒯' ∪ 𝒯_keep := fun T hT ↦ by
      by_cases hd : T ∈ 𝒯' <;> [exact Or.inl hd; exact Or.inr ⟨hT, hd⟩]
    have hle := (Cardinal.mk_le_mk_of_subset hunion).trans (Cardinal.mk_union_le _ _)
    rw [hcardL] at hle
    exact hle.not_gt (Cardinal.add_lt_of_lt hinf hlose_lt hlt')
  refine ⟨𝒯_keep, ?_, fun T hT ↦ ?_, hjoint.mono Set.sdiff_subset⟩
  · simpa [iterWeb_hatA] using hkeep_card
  · by_contra hnot
    exact hT.2 ⟨hT.1, hnot⟩

/-- `#↥(iterWeb L n).popularSet < #↥L.hatA` for every $n < \omega$ when `#↥L.hatA` is regular and
`#↥L.hatB < #↥L.hatA` (`arXiv:2410.19583v2`, Section 3.2, `cor: On small`). -/
theorem card_popularSet_lt (L : PartiallyLinkedWeb V)
    (hreg : (#↥L.hatA).IsRegular) (hBA : #↥L.hatB < #↥L.hatA) :
    ∀ n : ℕ, #↥(iterWeb L n).popularSet < #↥L.hatA
  | 0 =>
    (Cardinal.mk_le_mk_of_subset (PartiallyLinkedWeb.popularSet_subset_hatB (L := L))).trans_lt hBA
  | n + 1 => by
    classical
    let κ : Cardinal.{u} := #↥L.hatA
    have hinf : ℵ₀ ≤ κ := hreg.aleph0_le
    have ihn := card_popularSet_lt L hreg hBA n
    by_contra hge
    rw [not_lt] at hge
    let M := iterWeb L n
    let M' := iterWeb L (n + 1)
    let Cdiff := M'.popularSet \ M.popularSet
    have hC_ge : κ ≤ #↥Cdiff := by
      by_contra hlt
      have hlt' : #↥Cdiff < κ := not_le.mp hlt
      have hunion : M'.popularSet ⊆ M.popularSet ∪ Cdiff := fun v hv ↦ by
        by_cases hM : v ∈ M.popularSet <;> [exact Or.inl hM; exact Or.inr ⟨hv, hM⟩]
      have hle := (Cardinal.mk_le_mk_of_subset hunion).trans (Cardinal.mk_union_le _ _)
      exact (hge.trans hle).not_gt (Cardinal.add_lt_of_lt hinf ihn hlt')
    obtain ⟨C, hC_sub, hC_card⟩ := Cardinal.le_mk_iff_exists_subset.mp hC_ge
    let ι := κ.ord.ToType
    have hιcard : #ι = κ := Cardinal.mk_ord_toType κ
    let e : ι ≃ ↥C := (Cardinal.eq.mp (hιcard.trans hC_card.symm)).some
    let 𝒯v : ↥C → Set (Trail V) := fun v ↦ (hC_sub v.2).1.2.choose
    have h𝒯v_spec : ∀ v : ↥C, #↥(𝒯v v) = κ ∧ (∀ T ∈ 𝒯v v, IsAugmentingTrail M' T) ∧
        IsVJoint v.1 (𝒯v v) := fun v ↦ by
      have h := (hC_sub v.2).1.2.choose_spec
      refine ⟨?_, h.2.1, h.2.2⟩
      exact h.1.trans (congrArg (fun S : Set V ↦ (#↥S : Cardinal.{u})) (iterWeb_hatA L (n + 1)))
    let ChoiceTy : ι → Type u := fun α ↦ {T : Trail V // T ∈ 𝒯v (e α)}
    have hexStep : ∀ (α : ι) (g : ∀ β : ι, β < α → ChoiceTy β),
        ∃ c : ChoiceTy α, ∀ β hβ, Disjoint c.1.vertSet (g β hβ).1.vertSet := by
      intro α g
      let 𝒯α : Set (Trail V) := Set.range fun β : Set.Iio α ↦ (g β.1 β.2).1
      let Z : Set V := trailVertSet 𝒯α
      have hα_lt : #(Set.Iio α) < κ := by
        have := Cardinal.mk_Iio_lt α (by rw [Ordinal.type_toType, hιcard])
        rwa [hιcard] at this
      have h𝒯α_lt : #↥𝒯α < κ :=
        (Cardinal.mk_range_le (f := fun β : Set.Iio α ↦ (g β.1 β.2).1)).trans_lt hα_lt
      have hZ_lt : #↥Z < κ := card_vertSet_biUnion_lt hinf h𝒯α_lt
      have hv_notZ : (e α).1 ∉ Z := by
        intro hvZ
        rcases mem_trailVertSet_iff.mp hvZ with ⟨R, ⟨β, rfl⟩, hvR⟩
        let Rβ := (g β.1 β.2).1
        change (e α).1 ∈ Rβ.vertSet at hvR
        have haugR := (h𝒯v_spec (e β.1)).2.1 _ (g β.1 β.2).2
        have hterR := (h𝒯v_spec (e β.1)).2.2.1 _ (g β.1 β.2).2
        rcases List.mem_iff_getElem.mp hvR with ⟨idx, hidx, hvidx⟩
        by_cases hil : idx + 1 < Rβ.verts.length
        · exact haugR.1.notMem_hatB_of_lt_last hil (hvidx ▸ (hC_sub (e α).2).1.1)
        · have heq_idx : idx = Rβ.verts.length - 1 := by omega
          have heqv : (e α).1 = (e β.1).1 := by
            rw [← hvidx, ← hterR, Trail.terVert_eq_getLast_idx]
            subst heq_idx; rfl
          exact (ne_of_lt (Set.mem_Iio.mp β.2)).symm (e.injective (Subtype.ext heqv))
      have hbad := card_disjoint_from_v_joint_meeting_lt (h𝒯v_spec (e α)).2.2 hv_notZ hZ_lt
      have hex : ∃ T ∈ 𝒯v (e α), Disjoint T.vertSet Z := by
        by_contra hno
        push Not at hno
        have hsub : 𝒯v (e α) ⊆ {T ∈ 𝒯v (e α) | (T.vertSet ∩ Z).Nonempty} := fun T hT ↦
          ⟨hT, Set.not_disjoint_iff_nonempty_inter.mp (hno T hT)⟩
        have hle := Cardinal.mk_le_mk_of_subset hsub
        rw [(h𝒯v_spec (e α)).1] at hle
        exact hbad.not_ge hle
      obtain ⟨T, hT, hTZ⟩ := hex
      refine ⟨⟨T, hT⟩, fun β hβ ↦ hTZ.mono_right ?_⟩
      intro x hx
      exact mem_trailVertSet_iff.mpr
        ⟨(g β hβ).1, Set.mem_range.mpr ⟨(⟨β, hβ⟩ : Set.Iio α), rfl⟩, hx⟩
    let recStep : ∀ (α : ι), (∀ β : ι, β < α → ChoiceTy β) → ChoiceTy α := fun α g ↦
      (hexStep α g).choose
    let seq : ∀ α : ι, ChoiceTy α := WellFoundedLT.fix recStep
    have hseq_eq : ∀ α : ι, seq α = recStep α fun β _ ↦ seq β := WellFoundedLT.fix_eq recStep
    have hdisj_seq : ∀ α β : ι, β < α → Disjoint (seq α).1.vertSet (seq β).1.vertSet := by
      intro α β hβα
      rw [hseq_eq α]
      exact (hexStep α fun γ _ ↦ seq γ).choose_spec β hβα
    let seqTrail : ι → Trail V := fun α ↦ (seq α).1
    have hseq_inj : Function.Injective seqTrail := fun α β heq ↦ by
      rcases lt_trichotomy α β with h | rfl | h
      · exfalso
        have hmem : (seq α).1.inVert ∈ (seq β).1.vertSet := by
          change (seqTrail α).inVert ∈ (seqTrail β).vertSet
          rw [heq]; exact (seq β).1.inVert_mem_vertSet
        exact Set.disjoint_left.mp (hdisj_seq β α h) hmem (seq α).1.inVert_mem_vertSet
      · rfl
      · exfalso
        have hmem : (seq α).1.inVert ∈ (seq β).1.vertSet := by
          change (seqTrail α).inVert ∈ (seqTrail β).vertSet
          rw [heq]; exact (seq β).1.inVert_mem_vertSet
        exact Set.disjoint_left.mp (hdisj_seq α β h) (seq α).1.inVert_mem_vertSet hmem
    let 𝒯 : Set (Trail V) := Set.range seqTrail
    have h𝒯_card : #↥𝒯 = κ := by
      have h := Cardinal.mk_range_eq_of_injective hseq_inj
      simp only [Cardinal.lift_id] at h
      rw [h, hιcard]
    have h𝒯_disj : AreDisjoint 𝒯 := by
      rintro _ ⟨α, rfl⟩ _ ⟨β, rfl⟩ hne
      rcases lt_trichotomy α β with h | rfl | h
      · exact (hdisj_seq β α h).symm
      · exact (hne rfl).elim
      · exact hdisj_seq α β h
    have h𝒯_aug : ∀ T ∈ 𝒯, IsAugmentingTrail M' T := by
      rintro _ ⟨α, rfl⟩
      exact (h𝒯v_spec (e α)).2.1 _ (seq α).2
    exact (iterWeb_key_no_kappa L hreg hBA (n + 1)).1 ⟨𝒯, h𝒯_card, h𝒯_disj, h𝒯_aug⟩

end KeyLemmaAndCorollaries

end Papers.arxiv_2410_19583
