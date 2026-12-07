# Location-Driven Programmable Wireless Environments through Light-emitting RIS (LeRIS)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization under standard Lean axioms of the paper
*"Location-Driven Programmable Wireless Environments through Light-emitting RIS (LeRIS)"*
by Dimitrios Bozanis, Dimitrios Tyrovolas, Vasilis K. Papanikolaou, Sotiris A. Tegos,
Panagiotis D. Diamantoulakis, Christos K. Liaskos, Robert Schober, and George K. Karagiannidis
(`arXiv:2412.04989v1`).

## Source & Attribution

- **Title**: *Location-Driven Programmable Wireless Environments through Light-emitting RIS (LeRIS)*
- **Author(s)**: Dimitrios Bozanis, Dimitrios Tyrovolas, Vasilis K. Papanikolaou, Sotiris A. Tegos, Panagiotis D. Diamantoulakis, Christos K. Liaskos, Robert Schober, George K. Karagiannidis
- **Copyright**: Copyright © 2024 Dimitrios Bozanis, Dimitrios Tyrovolas, Vasilis K. Papanikolaou, Sotiris A. Tegos, Panagiotis D. Diamantoulakis, Christos K. Liaskos, Robert Schober, George K. Karagiannidis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.04989 (`arXiv:2412.04989v1`); arXiv cs.NI (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

In `arXiv:2412.04989v1` (`draft1.tex`), five source details require explicit formal clarification and repaired or supplementary theorems (every compiled definition, lemma, proposition, and remark in the paper is formalized under standard Lean axioms, with no omitted downstream claims):

1. **Non-Concyclicity and Non-Collinearity in Section IV-B, Lemma 1 (`draft1.tex` lines 356–370)**:
   - **Printed statement**: Lemma 1 states that the UE position can be determined using four coplanar LEDs provided no two LEDs are equidistant from the UE when the LED plane is parallel to the UE plane.
   - **Mathematical resolution**: In Appendix A, `estZDenominator` (the denominator of Eq. (42)) factors as a non-zero multiple of the $4 \times 4$ concyclicity/collinearity determinant `concyclicDet` (`estZDenominator_eq_concyclicDet`). If the four coplanar LEDs lie on a common circle (or line), `concyclicDet = 0` and `estZDenominator = 0` even when all four LED-to-UE distances are pairwise distinct and the UE plane is parallel to the LED plane; sphere inversion produces a distinct UE position yielding identical LoS RSS measurements from all four LEDs.
   - **Formal theorems**: `Papers.arxiv_2412_04989.lemma_1_concyclic_rss_nonidentifiability` (in `PlanarLocalization.lean`) proves this explicit four-LED unit-circle counterexample, while `Papers.arxiv_2412_04989.lemma_1_geometric_unique_recovery` and `Papers.arxiv_2412_04989.lemma_1_parallel_plane_geometric_recovery` prove exact unique recovery whenever `concyclicDet ≠ 0` and $d_{l,1} \ne d_{l,2}$.

2. **Exponent and Orientation Condition in Section IV-B, Proposition 1 (`draft1.tex` lines 411–426, Eqs. (20)–(22) and proof Eqs. (23)–(25))**:
   - **Printed statement**: Proposition 1 combines the incidence-angle cosine ratios $\frac{\cos(\psi_{a,1})}{\cos(\psi_{a,i})} = \frac{\hat{d}_{l,i}}{\hat{d}_{l,1}}$ (Eqs. (23)–(25), $i \in \{2, 3, 4\}$) with the distance estimator Eq. (18) and the squared distance ratio definitions $\alpha_{i-1} = \left(\frac{P_{r,i}\cos(\psi_{a,1})}{P_{r,1}\cos(\psi_{a,i})}\right)^{2/(m_l+2)} = \left(\frac{\hat{d}_{l,1}}{\hat{d}_{l,i}}\right)^2$ (Eqs. (32), (33), and (40)) to write $\alpha_{i-1} = \left(\frac{P_{r,i}}{P_{r,1}}\right)^{2/(m_l+1)}$ (Eqs. (20)–(22)).
   - **Mathematical resolution**: First, the cosine-ratio identity $\frac{\cos(\psi_{a,1})}{\cos(\psi_{a,i})} = \frac{\hat{d}_{l,i}}{\hat{d}_{l,1}}$ for LEDs sharing $(y, z)$-coordinates holds precisely when the UE normal satisfies $n_x = 0$ (UE plane parallel to the $x$-axis) and fails whenever $n_x \ne 0$ and $x_1 \ne x_i$. Second, substituting $\frac{\cos(\psi_{a,1})}{\cos(\psi_{a,i})} = \frac{\hat{d}_{l,i}}{\hat{d}_{l,1}} = \alpha_{i-1}^{-1/2}$ into $\alpha_{i-1} = \left(\frac{P_{r,i}}{P_{r,1}} \frac{\cos(\psi_{a,1})}{\cos(\psi_{a,i})}\right)^{2/(m_l+2)}$ gives $\alpha_{i-1}^{(m_l+2)/2} = \frac{P_{r,i}}{P_{r,1}}\,\alpha_{i-1}^{-1/2}$, hence $\alpha_{i-1} = \left(\frac{P_{r,i}}{P_{r,1}}\right)^{2/(m_l+3)}$ with exponent $\frac{2}{m_l+3}$ rather than $\frac{2}{m_l+1}$.
   - **Formal theorems**: `Papers.arxiv_2412_04989.cosine_ratio_eq_distance_ratio_of_parallel_x_axis` and `Papers.arxiv_2412_04989.cosine_ratio_ne_distance_ratio_of_nx_ne_zero` characterize Eqs. (23)–(25); `Papers.arxiv_2412_04989.proposition_1_exponent_counterexample` and `Papers.arxiv_2412_04989.proposition_1_physical_exponent_counterexample` (in `Proposition1Analysis.lean`) exhibit concrete disproofs of the printed $2/(m_l+1)$ formula for $m_l = 2$, while `Papers.arxiv_2412_04989.alphaRatio_eq_alphaProp1Exact` and `Papers.arxiv_2412_04989.proposition_1_alpha_repaired` prove the exact formula $\alpha_{i-1} = (P_{r,i}/P_{r,1})^{2/(m_l+3)}$.

3. **Collinear Same-Height LED Placement in Section IV-B, Proposition 1 (`draft1.tex` lines 410–417 and Appendix A Eqs. (37) and (42), lines 1523 and 1545)**:
   - **Printed statement**: Proposition 1 places all four LEDs at the same height $z = z_{\mathrm{L}}$ on $y = 0$, namely $\mathrm{A} \equiv (x_{\mathrm{A}}, 0, z_{\mathrm{L}})$, $\mathrm{B} \equiv (x_{\mathrm{B}}, 0, z_{\mathrm{L}})$, $\mathrm{C} \equiv (x_{\mathrm{C}}, 0, z_{\mathrm{L}})$, and $\mathrm{D} \equiv (x_{\mathrm{D}}, 0, z_{\mathrm{L}})$, and states that all three coordinates $(\hat{x}_u, \hat{y}_u, \hat{z}_u)$ are obtained from Eqs. (36), (34), and (42).
   - **Mathematical resolution**: When $z_1 = z_2 = z_3 = z_4 = z_{\mathrm{L}}$, all four LEDs are collinear along $y = 0, z = z_{\mathrm{L}}$, so $\xi_1 = 0$ (Eq. (37)) and the denominator `estZDenominator` of Eq. (42) vanishes identically for all parameters (reflecting axial symmetry around the LED line in the $yz$-plane). In the collinear layout, Eq. (36) recovers $\hat{x}_u = \xi_3 / \xi_2$ and Eq. (34) recovers the transverse distance $\sqrt{\hat{y}_u^2 + (\hat{z}_u - z_{\mathrm{L}})^2}$ (recovering $\hat{y}_u$ when $\hat{z}_u = z_{\mathrm{L}}$), whereas recovering all three coordinates $(\hat{x}_u, \hat{y}_u, \hat{z}_u)$ via Eqs. (36), (34), and (42) requires four coplanar LEDs on $y = 0$ that do not all share the same $z$-coordinate (`concyclicDet ≠ 0`).
   - **Formal theorems**: `Papers.arxiv_2412_04989.xi1_eq_zero_of_collinear_height`, `Papers.arxiv_2412_04989.estZDenominator_eq_zero_of_collinear_height`, and `Papers.arxiv_2412_04989.collinear_height_rss_nonidentifiability` establish the vanishing denominator and two-point reflection ambiguity across $z = z_{\mathrm{L}}$; `Papers.arxiv_2412_04989.proposition_1_collinear_x_and_radial_recovery` proves axial and radial recovery in the collinear case; and `Papers.arxiv_2412_04989.proposition_1_planar_localization_repaired` (with non-vacuity witness `Papers.arxiv_2412_04989.planar_rss_localization_intended_domain_nonvacuity` in `LatcConfiguration.lean`) establishes unique 3D coordinate recovery for non-concyclic, non-collinear four-LED placements on $y = 0$ using $\alpha_{i-1} = (P_{r,i}/P_{r,1})^{2/(m_l+3)}$.

4. **Solvability Constraint Indexing and Non-Necessity in Appendix A (`draft1.tex` lines 1550–1578, Eqs. (43)–(45) and Eqs. (46)–(48))**:
   - **Printed statement**: Line 1556 states in prose that $\alpha_1 \ne \alpha_3$ and $\alpha_3 \ne 1$ must hold for the denominator of Eq. (42) to be non-zero, and writes Eq. (44) ($\frac{\cos(\psi_{a,2})}{P_{r,2}} \ne \frac{\cos(\psi_{a,4})}{P_{r,4}}$) and Eq. (45) ($\frac{\cos(\psi_{a,1})}{P_{r,1}} \ne \frac{\cos(\psi_{a,3})}{P_{r,3}}$), followed by Eq. (46) ($d_{l,1} \ne d_{l,2}$), Eq. (47) ($d_{l,1} \ne d_{l,3}$), and Eq. (48) ($d_{l,2} \ne d_{l,4}$).
   - **Mathematical resolution**: Eq. (45) and Eq. (47) correspond to $\alpha_2 \ne 1$ (`alpha2_ne_one_iff_con3`, `con3_iff_dist2`), whereas the prose condition $\alpha_3 \ne 1$ corresponds to $\frac{\cos(\psi_{a,1})}{P_{r,1}} \ne \frac{\cos(\psi_{a,4})}{P_{r,4}}$ and $d_{l,1} \ne d_{l,4}$ (`alpha3_ne_one_iff`, `con3_prose_iff_dist14`). Moreover, `estZDenominator` factors as a non-zero multiple of the $4 \times 4$ concyclicity/collinearity determinant `concyclicDet` whenever $d_{l,1} \ne d_{l,2}$ (`estZDenominator_eq_concyclicDet`), so none of $\alpha_3 \ne 1$, $\alpha_1 \ne \alpha_3$, or $\alpha_2 \ne 1$ is individually necessary for `estZDenominator ≠ 0` and unique recovery (`appendix_a_line1556_alpha3_eq_one_counterexample`, `appendix_a_line1556_alpha1_eq_alpha3_counterexample`, `appendix_a_con3_alpha2_eq_one_counterexample` in `PlanarLocalization.lean`).

5. **Intermediate Proof Step in Section IV-B, Proposition 2 (`draft1.tex` line 507, Eq. (27))**:
   - **Printed statement**: In the proof of Proposition 2, Eq. (27) factors $\Delta d = d_l - \hat{d}_l$ with $(1/P_{\mathrm{LoS}} - 1/P_r)^{1/(m_l+2)}$ in place of $(1/P_{\mathrm{LoS}})^{1/(m_l+2)} - (1/P_r)^{1/(m_l+2)}$.
   - **Mathematical resolution**: Strict subadditivity of $x \mapsto x^{1/(m_l+2)}$ for $m_l + 1 > 0$ makes the true localization error strictly smaller than the printed Eq. (27) expression (`prop2_proof_step_37_discrepancy` in `OpticalChannel.lean`), while Proposition 2's main formula Eq. (26) holds verbatim (`proposition_2_localization_error`).

6. **Preserved Paper-Literal Definitions and Angle Conventions**:
   - **`halfPowerBeamwidth` (Section IV-A, `draft1.tex` line 300)**: `OpticalChannel.lean` preserves the source paper's literal formula $\Psi_{1/2} = \cos^{-1}(e^{-m_l / \ln 2})$ rather than the standard Lambertian inversion $\cos^{-1}(e^{-\ln 2 / m_l})$; this auxiliary definition is not used in any downstream theorem.
   - **`impingingPhase` (Section III, Eq. (4))**: `BeamSteering.lean` preserves the source paper's literal Eq. (4) expression, which writes $(m - \tfrac{1}{2})$ in both the $x$- and $z$-terms without the index $n$; in the steered far-field and beam-steering theorems, the impinging phase $\omega_{mn}$ is abstracted as an arbitrary function `ω : ℕ → ℕ → ℝ` that cancels exactly under Eq. (5).
   - **Proposition 3 angle conventions (Section III Eq. (5) and Section IV-C Eqs. (28)–(29))**: `LatcConfiguration.lean` mirrors Eq. (5) and Eqs. (28)–(29) verbatim, preserving the paper's convention of writing $\sin(\hat{\theta}_r)$ in Eq. (5) alongside the elevation-angle definition in Eq. (28) and the single-argument $\tan^{-1}$ formula for $\hat{\phi}_r$ in Eq. (29); accordingly, `latc_angles_unique_of_spherical_direction` and `latcInducedPhaseShift_cartesian_eq` explicitly guard the half-space $\hat{x}_u > x_c$ and angular domain $(-\pi/2, \pi/2)$.

## Mathematical Scope

All mathematical models, closed-form localization systems, lemmas, propositions, and analytical
results of `arXiv:2412.04989v1` are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside the namespace `Papers.arxiv_2412_04989`:

1. **Programmable Wireless Environment Geometry and Localization-Driven Beam Steering (Sections II & III)**:
   - Three-dimensional spatial coordinates `Point3D` (`EuclideanSpace ℝ (Fin 3)`, `point3D`,
     `euclideanDist`) for the access point (AP), user equipment (UE), LED anchors, and the
     $M \times N$ reconfigurable intelligent surface (RIS) centered at $O = (x_c, 0, z_c)$ in the
     $xz$-plane (`risCenter`).
   - Wavenumber $k_0 = 2\pi / \lambda$ (`wavenumber`), element relative phase shift
     $\zeta_{mn}(\theta, \phi)$ (Eq. (3), `relativePhaseShift`), impinging phase $\omega_{mn}$
     (Eq. (4), `impingingPhase`), and induced beam-steering phase shift $\Phi_{mn}$ (Eq. (5),
     `inducedPhaseShift`).
   - Exact impinging-phase cancellation and coherent phase alignment across all $M \times N$
     reflecting elements when steered toward $(\hat{\theta}_r, \hat{\phi}_r) = (\theta, \phi)$
     (`elementTotalPhase_with_inducedPhaseShift`, `elementTotalPhase_aligned`,
     `norm_farFieldSteered_aligned`, `normSq_farFieldSteered_aligned`).
   - Far-field scattering function $F(\theta, \phi)$ (Eq. (2), `farField`,
     `farFieldSteered`), directional RIS gain $G(\theta, \phi)$ and $G(\theta_u, \phi_u)$ (Eqs. (1)
     and (6), `risGain`, `risGainUE`, `radiatedPowerIntegral_pos_of_aligned`),
     positional offset model $\Delta_o$ (`displacedRisCenter`, `elementTotalPhaseWithOffset`,
     `farFieldWithPositionalOffset`), effective area $A_{\mathrm{eff}}$ (Eq. (8),
     `risEffectiveArea`), path loss $C_0$ and $l_p$ (`referencePathLoss`, `totalPathLoss`),
     received RF signal $y$ (Eq. (7), `receivedSignal`), and achievable spectral
     efficiency $R$ (Eq. (9), `spectralEfficiency`,
     `spectralEfficiency_le_perfectAlignment`).
2. **Optical Wireless Channel and Distance Localization Error (Sections IV-A & IV-B)**:
   - Optical channel decomposition $h_i = h_{i,\mathrm{L}} + h_{i,\mathrm{N}}$ (Eq. (10),
     `totalOpticalChannelGain`), line-of-sight Lambertian channel gain $h_{i,\mathrm{L}}$ (Eq. (11),
     `losChannelGain`), LED half-power beamwidth $\Psi_{1/2}$
     (`halfPowerBeamwidth`), photodiode concentrator gain $g_c(\psi_{a,i})$ (Eq. (12),
     `concentratorGain`), and first-order reflection path surface integrals $h_{i,j}^{\mathrm{RP}}$
     and $h_{i,\mathrm{N}}$ (Eqs. (13)–(14), `reflectionPathGain`, `nlosChannelGain`).
   - Measured optical power $P_{r,i} = P_{\mathrm{LoS},i} + P_{\mathrm{NLoS},i} + P_{n,i}$
     (Eq. (15), `measuredOpticalPower`), estimated LoS channel gain
     $\hat{h}_{i,\mathrm{L}} = P_{r,i} / P_{o,i}$ (Eq. (16),
     `estimatedLosChannelGain`), angle of departure $\psi_{d,i}$ (Eq. (17),
     `departureAngle`), RSS distance estimator $\hat{d}_{l,i}$ (Eq. (18),
     `estimatedDistance`), exact distance recovery under pure LoS power
     (`estimatedDistance_eq_actual_of_losPower`), and Cartesian coordinate RSS equations
     (Eq. (19), `rssCartesianLHS_eq_rssCartesianRHS`, and Appendix A Eq. (30),
     `rssCartesianLHS_zero_eq_rssCartesianRHS`).
   - **Proposition 2** (`proposition_2_localization_error`): Closed-form distance localization
     error $\Delta d = d_l - \hat{d}_l$ in terms of the optical LoS-to-NLoS ratio
     $K_{\mathrm{opt}} = P_{\mathrm{LoS}} / P_{\mathrm{NLoS}}$ (Eq. (26) and
     proof step Eq. (27), `distance_error_factored_diff`, `prop2_proof_step_37_discrepancy`),
     positivity bounds (`distanceLocalizationError_bounds`), and strict decrease with respect to
     $K_{\mathrm{opt}}$ (`distanceLocalizationError_strictAnti_K_opt`).
3. **Closed-Form 3D Optical RSS Localization System, Concyclicity, and Proposition 1 (Section IV-B & Appendix A)**:
   - Squared distance ratio parameters $\alpha_1, \alpha_2, \alpha_3$ (Eqs. (32), (33), and (40),
     `alphaRatio`), pairwise ratio equation (Eq. (31),
     `sq_dist_ratio_eq_alphaRatio`), closed-form estimator $\hat{y}_u$ (Eq. (34),
     `estimatedY`, `y_eq_estimatedY`), linear elimination system and coefficients
     $\xi_1, \xi_2, \xi_3$ for $\hat{x}_u$ (Eqs. (35)–(39),
     `xi1`, `xi2`, `xi3`, `estimatedX`, `x_eq_estimatedX`), and
     rational closed-form estimator $\hat{z}_u$ (Eqs. (41)–(42),
     `estZNumerator`, `estZDenominator`, `estimatedZ`, `z_eq_estimatedZ`).
   - Solvability constraints (Eqs. (43)–(45),
     `alpha1_ne_one_iff_con1`, `alpha1_ne_alpha3_iff_con2`, `alpha2_ne_one_iff_con3`,
     `alpha3_ne_one_iff`), parallel-plane non-equidistance equivalences (Eqs. (46)–(48),
     `con1_iff_dist1`, `con3_iff_dist2`, `con2_iff_dist3`,
     `con3_prose_iff_dist14`), and **Lemma 1** (`lemma_1_rss_localization`,
     `lemma_1_parallel_plane_localization`, `lemma_1_rss_localization_swap`,
     `lemma_1_geometric_unique_recovery`, `lemma_1_concyclic_rss_nonidentifiability`).
   - $4 \times 4$ concyclicity and collinearity determinant `concyclicDet` (`Matrix.det`),
     exact factorization `estZDenominator_eq_concyclicDet`, and vanishing criteria
     (`concyclicDet_eq_zero_of_concyclic`, `concyclicDet_eq_zero_of_collinear`,
     `estZDenominator_eq_zero_of_concyclic`, `estZDenominator_eq_zero_of_collinear`).
   - **Proposition 1** and **Remark 3**: Incidence-angle cosine ratio projection
     (`incidenceCosine`, Eqs. (23)–(25),
     `cosine_ratio_eq_distance_ratio_of_parallel_x_axis`,
     `cosine_ratio_ne_distance_ratio_of_nx_ne_zero`), angle-free power-ratio reduction
     (Eqs. (20)–(22), `alphaRatio_eq_alphaProp1Exact`, `proposition_1_alpha_repaired`,
     `remark_3_parallel_plane_alpha`), and the formal counterexamples and repairs documented in
     `## Formalization Notes`.
4. **LATC-Based RIS Configuration and Indoor PWE Benchmarks (Sections IV-B, IV-C & V)**:
   - **Proposition 3** (`proposition_3_latc_induced_phase_shift`): Estimated elevation and azimuth
     angles $\hat{\theta}_r$ and $\hat{\phi}_r$ (Eqs. (28)–(29),
     `estimatedElevationAngle`, `estimatedAzimuthAngle`), right-triangle sine/cosine/tangent
     identities (`tan_estimatedElevationAngle`, `tan_estimatedAzimuthAngle`,
     `sin_estimatedElevationAngle`, `cos_estimatedElevationAngle`, `sin_estimatedAzimuthAngle`,
     `cos_estimatedAzimuthAngle`), LATC phase configuration (`latcInducedPhaseShift`,
     `inducedPhaseShift_eq_proposition_3_of_spherical_direction`), and end-to-end LATC
     localization-to-beam-steering optimality (`latcEndToEnd_rss_to_beamSteering`).
   - **Section V PWE Benchmarks (Tables I & II)**: Concrete 3D coordinates of Ceiling LEDs 1–4,
     LeRIS center, and LeRIS LEDs 1–4, spatial diversity remarks (`remark_1_equidistant_degeneracy`,
     `remark_2_no_plane_parallel_to_both_ceiling_and_leris`), physical RF/optical parameters, and
     joint intended-domain non-vacuity verification (`pwe_intended_domain_nonvacuity`,
     `planar_rss_localization_intended_domain_nonvacuity`).

## Section-to-Module Mapping

| Paper Section | Content | Lean 4 Module |
| :--- | :--- | :--- |
| Sections II & III | PWE geometry, RIS array model, far-field scattering, directional gain, RF link budget, spectral efficiency, positional offset $\Delta_o$ | `Papers/arxiv_2412_04989/BeamSteering.lean` |
| Sections IV-A & IV-B | Optical LoS/NLoS channel model, concentrator gain, RSS distance estimator, Cartesian RSS equation, Proposition 2 localization error | `Papers/arxiv_2412_04989/OpticalChannel.lean` |
| Appendix A (Eqs. (30)–(48)) | Closed-form 3D RSS localization system, solvability constraints, algebraic Lemma 1 | `Papers/arxiv_2412_04989/Localization.lean` |
| Section IV-B (Lemma 1) & Appendix A | $4 \times 4$ concyclicity determinant, `x ↔ z` coordinate swap, geometric uniqueness and non-identifiability of Lemma 1 | `Papers/arxiv_2412_04989/PlanarLocalization.lean` |
| Section IV-B (Proposition 1, Eqs. (20)–(22), Remark 3) | Incidence-angle cosine ratio projection, Remark 3, Proposition 1 exponent and collinearity counterexamples and repairs | `Papers/arxiv_2412_04989/Proposition1Analysis.lean` |
| Sections IV-B (Remarks 1–2), IV-C (Proposition 3, Eqs. (28)–(29)) & V | Proposition 3 LATC RIS phase configuration, 3D right-triangle trigonometry, Tables I & II PWE benchmarks, joint non-vacuity | `Papers/arxiv_2412_04989/LatcConfiguration.lean` |
| Umbrella | Top-level re-export of all paper modules | `Papers/arxiv_2412_04989.lean` |
