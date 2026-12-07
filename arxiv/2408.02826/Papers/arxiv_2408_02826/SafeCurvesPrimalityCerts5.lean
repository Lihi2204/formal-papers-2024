module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ali Shaaban, Almohammady S.
   Alsharkawy, Mohammad T. AbouKreisha, Mohammed Abdel Razek, "Efficient ECC-based
   authentication scheme for fog-based IoT environment", arXiv:2408.02826,
   https://arxiv.org/abs/2408.02826, DOI: https://doi.org/10.5121/ijcnc.2023.15404. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02826.SafeCurvesPrimality
import Papers.arxiv_2408_02826.SafeCurvesPrimalityCerts4
import Mathlib.Tactic.NormNum

/-!
# Kernel ECPP Primality Certificate (M-511 Subgroup Order, Upper Chain)

Pure Lean 4 kernel `Nat.Prime` proof for `m511N` from steps 0–6.
-/

public section

namespace Papers.arxiv_2408_02826

private theorem m511N_step_6_prime :
    Nat.Prime (0xec3b53de9b77a6a6233494f * 2 ^ 256 +
        0xd6e207219747f8262de5dae9d450d1a554d9fe08438285766455e86e03527227) := by
  have hcert : StepChain
      (repeatPow2 5 (jacSafeStep
        (0xec3b53de9b77a6a6233494f * 2 ^ 256 +
          0xd6e207219747f8262de5dae9d450d1a554d9fe08438285766455e86e03527227)
        0
        (0x84b294116effe8ed1d111b * 2 ^ 256 +
          0x75f64639de4ed16e29fbdcc10affe78f65c443d8991101b532a92b07279934b9)
        (0x75042ecc9c7ebd61c9f1af * 2 ^ 256 +
          0xf9344e92431c7d889d3ec5a99a33534c37d1c6cb3be4ff508bbc384c94dd5018)
        (0x5e0df476de1a5a56 * 2 ^ 256 +
          0xe3e7f76d5e5315359bc2f7ed8741989a45698863a6ae12a8070dd661c813a27f)))
      (fun st =>
        st.2.1.2.2 % (0xec3b53de9b77a6a6233494f * 2 ^ 256 +
            0xd6e207219747f8262de5dae9d450d1a554d9fe08438285766455e86e03527227) = 0 ∧
        st.2.2 = (0x8e58606dc48301abacaa5bb * 2 ^ 256 +
            0xf158a747db6d23a53e511a98579f0649745e9653c3a83f23967bb6df71558533))
      ((2 ^ 255 * 2 ^ 64), (0, 1, 0),
        1 % (0xec3b53de9b77a6a6233494f * 2 ^ 256 +
            0xd6e207219747f8262de5dae9d450d1a554d9fe08438285766455e86e03527227))
      [
        ((2 ^ 255 * 2 ^ 32),
          ((0xe704277b9d843b3a1acbd27 * 2 ^ 256 +
             0x57fb74243c9edecfa0e0a69fe04b78fa76bf440def414bb1a830823b22e75c10),
           (0x311c5e9fb63972613cce63 * 2 ^ 256 +
             0x3ee7309aa94316069dc51e312152250d62bd6a3f0efddfa81ca0e6d3039ff91f),
           (0xaf42febd77cb868eb1aa728 * 2 ^ 256 +
             0x4102286a1dd9b041f939200e5454269321145994e5e4870de2d9a10c349c0a3f)),
          (0x84571c8a2ed4828a8f11e93 * 2 ^ 256 +
            0xd9e5388a5351df3232999c9ea788332c9b2838ce072ece9665b8df5d21549403)),
        (2 ^ 255,
          ((0xb9dec2731dc2530f2ce5977 * 2 ^ 256 +
             0x632ea944d8dc64e89b179071ae448111212f83023ef682eb6d20a2a1f4b4947c),
           (0x2b7124e639ee0cbfc2c8f5 * 2 ^ 256 +
             0xa729b42ea139fbab6d9ffd0f53f80b2356348cd13b8fae195e79b8f66229df79),
           (0xb57c628dc1f455a977907de * 2 ^ 256 +
             0x6efaff9cc76c5070163da17057ed5b885dec2ef6bc359a31586668fdb70aa603)),
          (0x652ed623c66eb9422be69bb * 2 ^ 256 +
            0x8ef3a54958a8c616e8777ddc8356701e5313e79f41c03dce7408f5245671f2fb)),
        (2 ^ 223,
          ((0x54c82158ff27c3bf86d8b5e * 2 ^ 256 +
             0x7ca5d2c25656fcc873343aceeaab8911b4647a3b57387bfaa2c3b868cdbf3866),
           (0xcfc16eabaacd6e07984e368 * 2 ^ 256 +
             0x5b1cadd0c378afed23cd65c77fe69e81a23061da9710ba3342b3923e1908fd8b),
           (0xbec3921c6d995a7d266316f * 2 ^ 256 +
             0x563664b0a806d15e9d6fe760396847c684fe754b90bbd30e4c13032cf081e91e)),
          (0xc090e936d8aea2136200083 * 2 ^ 256 +
            0x1d268792854afb8c9a497c6d74ef5218f4cca819660a5549e44b7a845af79ec3)),
        (2 ^ 191,
          ((0x4d2d58b83c17c6834bad26b * 2 ^ 256 +
             0xfd78a147ed08990299390842a624fdf5878cc1d73b85e588a3167ddeaf744a70),
           (0xa22b4f86bd5cf12ee4026bc * 2 ^ 256 +
             0x3ab7ab2214a79e0d403fb3abfa4f2db10d2f56b3dcbdab172fffaf9d742d2318),
           (0x7998f787265ba31d450cb7e * 2 ^ 256 +
             0x7510b46730cd83f60b2df804b4d265991c0b15a57e200981bf13d95d530a11d)),
          (0x2d8613adb5d89e01032f05b * 2 ^ 256 +
            0x61d88d49d2826d09aede53e6a17e6d4d65b670742b3809c3170a78263ad707c1)),
        (2 ^ 159,
          ((0xb7a0326b9c0312ee42599bc * 2 ^ 256 +
             0xf0e31702748fbb967baccecc6745694ef77398e0e5e56f37a1a6065a1c1a0dc),
           (0x767e4fb29585b5d493874cc * 2 ^ 256 +
             0xc4fe380641b6c8e1c2bc6d6e434bdec558c70ba726e8354a39ea4b92b603bc49),
           (0xe73e2565df8f05103f871d9 * 2 ^ 256 +
             0x1ca54b7b6503dc286178fe3530cc101ba4d4503a543f53791d259efbaa97d4a0)),
          (0xab178102dfd8c91bb1498b4 * 2 ^ 256 +
            0x571c9987caee817bf56f3273678d7726f260bece9916fee0aad45cc9359a5f6f)),
        (2 ^ 127,
          ((0x481370b9b042aebfbebaa0d * 2 ^ 256 +
             0xfa59dc28cec1c2fd28d372144bbd67bc890974b2e4993f798fbb90f8a45cf6e9),
           (0x2fa9904b4fbdbddc2796c98 * 2 ^ 256 +
             0x76a122abb3a16b28af47de06452132704f2bc46f2036ea32e53e8b0528a409d8),
           (0x62e11238609e0e74ef00ee0 * 2 ^ 256 +
             0x31a27ccfbdff778979dd583b8cd54b7bda87b216ea6bcdc239f7828e0629d157)),
          (0x7e4226d29c97313f21822d5 * 2 ^ 256 +
            0xb36da30f844526ed989426e71d276abdb13c487d171ad0cbec439c8f96427ed)),
        (2 ^ 95,
          ((0x702b444010a8b627760c5f4 * 2 ^ 256 +
             0x50f8348426fb6f358dea57e06edf8a6ed5af328321e6f4a666164bf6076c3362),
           (0x8c2969ebbd74417ff847bc0 * 2 ^ 256 +
             0x5cbc848c846952c9aa43bd9e4394f081460fd9199501ca86cd5f3e028b53576d),
           (0x34889bf950cb782ebd17f43 * 2 ^ 256 +
             0x8e9b8d635cbabada58260408e80b6a4f5a1b7d7eccb5d508d73757bcfee360a)),
          (0xdaa84f79eb22c349f2ecc18 * 2 ^ 256 +
            0xbbc98c5d90e1bdd064f5b04e3904c4d7d78c2494f62bb93e8d4c203cbb92e908)),
        (2 ^ 63,
          ((0x3cedfe9d40365af51a134a9 * 2 ^ 256 +
             0xb586173f9908824305f8ddbf93b0623dfc60a6d4c68e3a1a4935e5efc9a7592d),
           (0x82cd9d13257be136f0d1989 * 2 ^ 256 +
             0xdc93cbcdc5e0e59358d2556ca54efb5b4dbab6fd1e810bfe04e8de1eca9f9830),
           (0x16eec39984f4fc378113248 * 2 ^ 256 +
             0xc6f8b6188bf2e34ff227272d5afeffa836196cf82d5c056a276669f95980c73e)),
          (0x12527e636d025a549f77068 * 2 ^ 256 +
            0xabe7c0a5c928242057762e6b13ed33641658f75a7411c80011bfcd3bfcae39e1)),
        (2 ^ 31,
          ((0xbf5addcfbeb1711bf23ac4a * 2 ^ 256 +
             0xc3ca41192250328084c051241e0a4a8458dcacc20bfeaa42d2e502df94edbc95),
           (0x82ec0e871995ea59be686c5 * 2 ^ 256 +
             0x669060500940807a9988a60d1d174e829312933cc1d6332de9e12309ac1dc92),
           (0xcfc8968ea515ed2d4b95 * 2 ^ 256 +
             0x283ff66a0c58660c60f21a0cb8b074106cb8e1dc7b4a1a307aef1e80da845c7)),
          (0x28ff9ef3295d51c0d54f782 * 2 ^ 256 +
            0x4cea5a43da0d098cd77b084a9fadef12c648a8f5fb4822f5546279724260cee3))
      ] := by
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact jacSafeLen_certifies_prime
    (b := 6)
    (s := 23002148087378442311530821875470025650624249130772622)
    (t := 303329181500088727032224692) (len := 9) _ rfl (by norm_num) (by norm_num)
    (by norm_num) (by decide) m511N_step_7_prime (by norm_num) (by norm_num) (by norm_num)
    (by rw [← pow_add]; congr 1)
    (by rw [show (9 + 1) * 2 ^ 5 = 255 + 65 from rfl, pow_add]; norm_num)
    (by norm_num) hcert

private theorem m511N_step_5_prime :
    Nat.Prime (0xd25006920c0a16e2674a6e5c66454f09 * 2 ^ 256 +
        0x916a59e09f80790b30c89a6b6e07536cecc5db5ec57011411cf7344230909a99) := by
  have hcert : StepChain
      (repeatPow2 5 (jacSafeStep
        (0xd25006920c0a16e2674a6e5c66454f09 * 2 ^ 256 +
          0x916a59e09f80790b30c89a6b6e07536cecc5db5ec57011411cf7344230909a99)
        0
        (0x15beff4962500dafba7dd44551841990 * 2 ^ 256 +
          0xb48b14935c1f0077bf2bed211795a878d2d625431b891c11a5959e2b19d26dad)
        (0x49141ae3d749fe4c04a132e88ca2570a * 2 ^ 256 +
          0x18c52885ed0825f5a3b2eed64274c1eeaceb491ad005f80c265db8b582058f36)
        (0xec3b53de9b77a6a6233494f * 2 ^ 256 +
          0xd6e207219747f8262de5dae9d450d1a554d9fe08438285766455e86e03527227)))
      (fun st =>
        st.2.1.2.2 % (0xd25006920c0a16e2674a6e5c66454f09 * 2 ^ 256 +
            0x916a59e09f80790b30c89a6b6e07536cecc5db5ec57011411cf7344230909a99) = 0 ∧
        st.2.2 = (0x6f4ebdec6432f41fa644102ae7c7047d * 2 ^ 256 +
            0xeb730396d269c2ab271b596c549b8f9b78d77dd31fcfc5dd8e91519f792aa4d3))
      ((2 ^ 255 * 2 ^ 96), (0, 1, 0),
        1 % (0xd25006920c0a16e2674a6e5c66454f09 * 2 ^ 256 +
            0x916a59e09f80790b30c89a6b6e07536cecc5db5ec57011411cf7344230909a99))
      [
        ((2 ^ 255 * 2 ^ 64),
          ((0xaca0e32b409b5b5ebe52522db975aa91 * 2 ^ 256 +
             0x2b8c4cc5aacc01006dadb66f7e23f80a9e1bd7435bc1d3b308cf293b9a58c53b),
           (0x7faf00a7eb30e627ef66e669d8e567f8 * 2 ^ 256 +
             0xe48c55603968b9577b77c9e946329e7c24e44c35010a996870bbc6d8bc19e0b),
           (0xa470f4a28cbee112280d26bf3efc7a06 * 2 ^ 256 +
             0x25f5f37f6b3a5c4b05753dc4f364406aa60c4cf6b6879915554ae9093de580f4)),
          (0x698de90d1608cd7618c501c0787ef47f * 2 ^ 256 +
            0x70add2b115ba907ca07a19a54b457472582bac1c633676b99471827aedf0e94)),
        ((2 ^ 255 * 2 ^ 32),
          ((0x541188f84c826893bab5146be01eaffe * 2 ^ 256 +
             0x8ecab7a0c2e880361260e446b0c9f41772f1b4a7a0e6f73f315ee3a4114c94fb),
           (0x5f5bae68bc1f043910719f403e0245a * 2 ^ 256 +
             0xd27ff848a77a3d6226330487ba863d30d20f93f2ff9e9f48b7d0694ade434e30),
           (0x828fbb0a1ba9a068bfa5e7ca4d1bb8e0 * 2 ^ 256 +
             0xf4278da42972a7b341fa87dc286fb3f394807cab02c60b7d4770092386fe3d08)),
          (0x5082f3c0747f3e97ab79a13d444a48b0 * 2 ^ 256 +
            0x77fac4fec60a9f36ef71189479e9721af8bf3d597ae6c6436b0f21df5374b35f)),
        (2 ^ 255,
          ((0x8de8337b1a4c8f5df4b5c68393c4d57e * 2 ^ 256 +
             0xb0649d7f466113fed93d7e7065065aabb5cbd9d23e804245fd321fe9231e72dc),
           (0x8eacaf3ad3b01091bba99d5fd554a78a * 2 ^ 256 +
             0xa83c11c8c8761c31b9b9a871faf2560b85f5a62bc13edcce331a55deeb12f785),
           (0x354fbd5bfd551aa81f06074155ad1f84 * 2 ^ 256 +
             0x8ab789ddba06701721374db0dfb4c5048270aa29ed1202ff65f51ec12eedff5a)),
          (0xcbe50663f2ab4131187aeb406c4e29f2 * 2 ^ 256 +
            0x5f463759a9266ee609e76b44c6040a5c060bd9c610d1e7b220659b1a92975add)),
        (2 ^ 223,
          ((0xa2c919afb7150b73e589849131ae7b53 * 2 ^ 256 +
             0x3b306920be95be2ae0249486481c71483e773ccfcc07a0fc877992893ca89827),
           (0x226a8d22e286cdaecfe445a0ee13b1ef * 2 ^ 256 +
             0x7f4b179c9317d4f33d9fc66b34e878f24e37e76f93e44c9ba69583f90cca2c3),
           (0x79ce864cb4c20c1b0b82ecf88bf8d371 * 2 ^ 256 +
             0x165eb913cc3e9ad00f4da77a75ee853f5758066ee406845809a3b30c6cf7d8e)),
          (0xcf671221222d3a63b78390473190a9b1 * 2 ^ 256 +
            0xd306c5e3a14798a13f1de75b00a5f460bb7d21e07fd2e823baf616fc7dd7c886)),
        (2 ^ 191,
          ((0xb68d92bfc6e53b27f851b2cfccbd08ee * 2 ^ 256 +
             0xe317cd2996fd7861f59bc7c6b61cbd07ed5ecba92563d19cda88c3516d41d63e),
           (0x816c11f05d0333c96892ae7da9033575 * 2 ^ 256 +
             0xca5eb12d240a3ededc33ae7eded55b1a2d8c6d4a57a69b43009129a330377bc5),
           (0x320b77a80d57ad45c5421011518fa547 * 2 ^ 256 +
             0xc92ac4890fc7a210191694f67ce8d829870bcea77a3a419be07144d671d96e11)),
          (0x8b382337a843c77a82ab40d21b9ba4ec * 2 ^ 256 +
            0x9c4c45094ed6216c12f18db731cf59cf482807efc3d010a1df7cdd33b9f90d8c)),
        (2 ^ 159,
          ((0x8221c79f334edead07aec1c336cf96e4 * 2 ^ 256 +
             0x3c9ae2dae8b24d0751012faa2322f161df473a9db058f61ee28db02d282c493f),
           (0x68c1c7e3fdda6faf54248694a24b6261 * 2 ^ 256 +
             0xf9a10957899885c545ce6a73bbd4a4a445f453a5a0216cbd7d87ec3310da2c90),
           (0x664a5cc55594ecee2c67398a350fa769 * 2 ^ 256 +
             0x125651aa3bf76146a39cfc817ad048e79b549fae7b2b0cdb485ffc77fcb293e8)),
          (0x3c8efeb8b9da7e1231478115aa20cf82 * 2 ^ 256 +
            0x2680454f9e0772b67de9802c3651f85d4eb32673a2bc09d84da93ea1b304e4c4)),
        (2 ^ 127,
          ((0xab9e403aaf42528479a1e6650aaea88d * 2 ^ 256 +
             0x59fe80b1b8dcc3a26d348eb74a903cfda1d50902f82ef61dd7131ff90dd1df1a),
           (0x164c511694050b71e41b9a398bf578de * 2 ^ 256 +
             0x8c0c19fdc90f0b2eb758b04b3a1e4c86532eff468f31586a9eed7ce4e98cf52a),
           (0x3327e7e31848df2dba39ff6285c85669 * 2 ^ 256 +
             0xf4bba36a955b334cb124608703abfdfbb5535c61408bbd0736037d3e69aed345)),
          (0x46a2846251dc8c7921e88587d57cd451 * 2 ^ 256 +
            0xed9195089e9ad65440bcee152e544dc47953bac6fec13f40d318c2da5a4372c8)),
        (2 ^ 95,
          ((0x326b02bf508a642257fdfc09aa07a2f5 * 2 ^ 256 +
             0xdcb7029b6e867e14aed24d7c75e7de2eb8bf050679bc45f0a6306c312f2495c9),
           (0xcefd2f90312b1ed5e9ef686449571a9d * 2 ^ 256 +
             0x5cae815014d01f3d4c4d32ae2c098f3e7b36c25ff7ed4927894445ccf12240f1),
           (0x2a88989592b6c7eafbee85be08ad1ae * 2 ^ 256 +
             0xb6512b68a037c8a88320baacd289c4144d1039d2cb8561c0a2c2c90fec8b1e46)),
          (0x4a00e63054341b5c3d3ec1b948f63aee * 2 ^ 256 +
            0xc7ec062e758f9ff83e8965f71d4a6c7bd694e8e9cb822f61b2f2f194307ce6ba)),
        (2 ^ 63,
          ((0x330df98e5b6f5a067888e599189adf7 * 2 ^ 256 +
             0x4cc733ded108284ad801766a1122669b9373e26b531e3987857d116986216aeb),
           (0x2e99aaed69d08e472bd954a6d9a07bc1 * 2 ^ 256 +
             0x116cc9790d88dcf2d08109beefd56ac7ef6679d778457d722b29f982695d3519),
           (0xcb053947b502baea2cc0032793e907ff * 2 ^ 256 +
             0xe1ec2a0c538befd0c49684dd37788bf0368240d547054a343b1fea6c27e353d1)),
          (0x5cd5604443af502673447791a19ae1bf * 2 ^ 256 +
            0x1f1169f31b6ef9d609c43cfc2dd4da99e459615afa2e383863ddcfda99341c55)),
        (2 ^ 31,
          ((0x6c5f2470f41ed6c58cebddff8b8dd8bf * 2 ^ 256 +
             0xf665cff749dcef38318b4e11ac0dd1b370392906e38b49db6310c405f266dbe0),
           (0x5ec22487efd4660660f42cea3f2b3370 * 2 ^ 256 +
             0xb0771223f2247e47e7ccef578d022f14678faf3038f8031271382e11da6c04d8),
           (0x136d4213dbaed271f71dc68ad7db7083 * 2 ^ 256 +
             0x335d635aafb2695136243c1b22e6faa659d93def83e6cb73be7ffa33fb2504b5)),
          (0x9a1481bdcc76ca45ec6b25986d1b04f7 * 2 ^ 256 +
            0xb35d400f782159e8c509a5114a8705948d5af48188597f4a621856dbcb9f12b0))
      ] := by
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact jacSafeLen_certifies_prime
    (b := 17)
    (s := 5689470255758894997807745638752890893914600671499964143531)
    (t := 150857154364768461223174580942) (len := 10) _ rfl (by norm_num) (by norm_num)
    (by norm_num) (by decide) m511N_step_6_prime (by norm_num) (by norm_num) (by norm_num)
    (by rw [← pow_add]; congr 1)
    (by rw [show (10 + 1) * 2 ^ 5 = 255 + 97 from rfl, pow_add]; norm_num)
    (by norm_num) hcert

private theorem m511N_step_4_prime :
    Nat.Prime (0xbfb9b3fd63b9b29ca4e97a5b7bbb6eed58f * 2 ^ 256 +
        0x53af2567be5899f10426222b713b92a03eb33157924d13e2850b349572d49b5) := by
  have hcert : StepChain
      (repeatPow2 5 (jacSafeStep
        (0xbfb9b3fd63b9b29ca4e97a5b7bbb6eed58f * 2 ^ 256 +
          0x53af2567be5899f10426222b713b92a03eb33157924d13e2850b349572d49b5)
        (0x236737c0029b14393f043b89355075a6440 * 2 ^ 256 +
          0x76d650597c112086da3f0bb4dbb6f48e24fc00d82aa0701c9ea5bc1e390049a7)
        (0x7864d867315b015430807fc35ac2a169c5 * 2 ^ 256 +
          0xd2b3b839c388f017bace282ccf6dc4a5e2fdf4b36df5804cebc954f745c3cf49)
        (0xafb5604f989de2b55cf497da524a8d190f6 * 2 ^ 256 +
          0xda953106aaf39d9306f07047363078b8c444ae4a53336c7186e7ec8ae0ebc72)
        (0xd25006920c0a16e2674a6e5c66454f09 * 2 ^ 256 +
          0x916a59e09f80790b30c89a6b6e07536cecc5db5ec57011411cf7344230909a99)))
      (fun st =>
        st.2.1.2.2 % (0xbfb9b3fd63b9b29ca4e97a5b7bbb6eed58f * 2 ^ 256 +
            0x53af2567be5899f10426222b713b92a03eb33157924d13e2850b349572d49b5) = 0 ∧
        st.2.2 = (0x4790ad49c34f039ba99af04f0dfbb57829e * 2 ^ 256 +
            0xd5d79d30a4f8a90128eca398e47469acab0c4f3c0aaed494756432ab43ccedeb))
      ((2 ^ 255 * 2 ^ 128), (0, 1, 0),
        1 % (0xbfb9b3fd63b9b29ca4e97a5b7bbb6eed58f * 2 ^ 256 +
            0x53af2567be5899f10426222b713b92a03eb33157924d13e2850b349572d49b5))
      [
        ((2 ^ 255 * 2 ^ 96),
          ((0x3aba1175dfc2756eeea749821dfe7d67207 * 2 ^ 256 +
             0xc96681872134bfaf424d811ee61df4c95b6f76ebee98d3ca16c406ff5b8b6e56),
           (0xd6eff87e347f63974a5586bed673935167 * 2 ^ 256 +
             0xa3eed7822da8d4bb941fa178d4b59d24855a2d3c0b4288dd1a2debb609978861),
           (0x5ae44ef996e10a3ad3294834849e41f0178 * 2 ^ 256 +
             0xce3e398bfb3a6eb5fe3dbc0c10d114a236a373ce5757f8c01a535d5cb7355997)),
          (0x8a2c66f95f541b771aadd8d0de007953dd7 * 2 ^ 256 +
            0x6aa7d6cd9f3b90491cb249455fc60d4f5376531e17623685f23238957d5a5da0)),
        ((2 ^ 255 * 2 ^ 64),
          ((0x71bba21377038b670c24bb8569abab4bb8d * 2 ^ 256 +
             0xa98e32c42ba29d7a426763f9a5c140e793a5d4f27a2db7081066e4a0dd4f1856),
           (0x4ff12e5b00c8deb646e85e2539b63700b89 * 2 ^ 256 +
             0x866d00642e6c8acf5561f116d4a94ed44d64f93485df3b89d39eafcd8273f86b),
           (0x8a3abf0b8be07de4f9c2e69ab3bf9aabef5 * 2 ^ 256 +
             0x7266fa3a6c47dfba0a2a0418f2320316e2a2fe627d41b553140384dc6106c5f3)),
          (0x8be4dd947688278c67872650314d48a49ef * 2 ^ 256 +
            0x2a123e1fa9325d3f1e18ee09dfbf5dbc8547e5c251d014df3a400856922bf84f)),
        ((2 ^ 255 * 2 ^ 32),
          ((0x2a82fc649967714261c942dd3b87195350 * 2 ^ 256 +
             0xd39df32ebca798750a25723e4b1b1f472f651ed59073c0bb094ed9616e644304),
           (0x11c616d6010ffa9a0eb0d0317cdec83ebb2 * 2 ^ 256 +
             0x9d6a25b339cf11766bd1a8b4c2eb2f0d281512992b1e780a85081ecee3fa6d16),
           (0xa837f0a490c8f67ec2f71491af7e4294b05 * 2 ^ 256 +
             0xd5ecbea8bb9f71a8f5ee9b89df76ea30c309bc0c9f4c53e0abccf0e512130e3d)),
          (0x9b6fcde3139a2828205f6f10c8873277569 * 2 ^ 256 +
            0x7f5850fb4bb2e827eea5f2f2595b86a826100375a72b78dd44fffd79c5f6395a)),
        (2 ^ 255,
          ((0x87aeb7a45f548ca0000a7677c782bc4adb4 * 2 ^ 256 +
             0x9df9e657ea29981c0d6ea183f8f25680db9fa5c6cc0200944dae2b633243f4b7),
           (0x67a16f8c224f439abd2ad805600b6a1663f * 2 ^ 256 +
             0x7270753d1f6c8e16c8540d604fdb8b44137b8d4e8b8f03a0021e6bc7c8949aa5),
           (0x499911a8c66233a3e1d996095de0ba57c94 * 2 ^ 256 +
             0x2073ff76e798ad6e60f9711ef896dae958642391c0944e1d1300536c9585d33f)),
          (0x57b1308c9c60d11170df632789ba31fa5fc * 2 ^ 256 +
            0xe5c56153975c598a3e3987f36c2b06eadf2423adb0b7efef7379b0ed4a1eb17c)),
        (2 ^ 223,
          ((0x1ff396e34842c27a71dfc739b02842e75d2 * 2 ^ 256 +
             0x3fe43d378ed33813937ce28139c698b9c67fe67093ce666932eb3b2c610559ea),
           (0x4ede8c39b254998b443c384cc586ec74595 * 2 ^ 256 +
             0x3ff62fe77b807ea4c6b990c4b05f6914f98b12a4140546287d0657f9ee274a1),
           (0x70c3770cf3ac3eff4be05ba7ba4049a61bd * 2 ^ 256 +
             0x83c9cf9e3aea208fff22d7423af93d135c5cc7d531eb1b27942aa5804e8b7dee)),
          (0x5fe1329d245180807ff1bd017cd7cc82476 * 2 ^ 256 +
            0x100b9d1cf4bc9513f9e68c20d7fd2874740d5bad8bae7284f0647942a67a7a95)),
        (2 ^ 191,
          ((0x8c2091fbfb2c8c8553587e58b81e5e27777 * 2 ^ 256 +
             0x17ac6661edfbfd4f2e5d01567b765f2c64727b42b5ddcaec7ac8c59bc67abbfc),
           (0xafe7081f3631c9b88038004a541448f9a05 * 2 ^ 256 +
             0xfd3ca9ff008b03846e0b4af6093775a506e560674bf7ddb87173e3fbe1ecf66f),
           (0xae5cc29f3a51060eac51282c2607cb071e2 * 2 ^ 256 +
             0xd6c04ebc77e09648cab782e4973bee82c62bfb58ca63bb96c6c2b0f20f89211)),
          (0x7001f45d55338903eb4084efe1f6890d6f8 * 2 ^ 256 +
            0xef43873f1e8afc1bcd48bd8387c4556d225428897d30fb00909443dfe31b31ed)),
        (2 ^ 159,
          ((0x30fa323c6b18c0c7ec63e35f84090bad1b6 * 2 ^ 256 +
             0x772a318f4cb656bd8160c7b55b74a0b09d3ca2f6ead9533f3afb6345ac88e31d),
           (0xaf3dea356eb26224e980b8dae08aa2b75b1 * 2 ^ 256 +
             0x984ed8d5c2a26e1b1549f537e0e757b42129d6f3075153f9bb985641a99fa6ac),
           (0x4d053f32e2f2a397062c44d721e0c746fc1 * 2 ^ 256 +
             0xbd12bb31314cd8b072b704d0fee15c25c3f0a90e40e6c4a8937fbceb5457a7a1)),
          (0x746b28e4d5a231d071ef9d12055fa8e8acf * 2 ^ 256 +
            0x41624e154ddaad5436a75e87e11dbc44288f2aa870b0d9a33800848e97c7e157)),
        (2 ^ 127,
          ((0x5d2c54f493a49828a983b43aa2bd9f67dfa * 2 ^ 256 +
             0x53d7343474c6984292f14dd0580a649a50b5a5813168d5ffc5d58b108bb23188),
           (0x53a5e2c445f5fdf0530abd2c630c4c76a1b * 2 ^ 256 +
             0x62d8837207dde933a79abc79fb9e27225e21a12cdce41ba8d94dae59a2d95df1),
           (0x418196ae20ad4b0f2373fcd1e1a3b053d62 * 2 ^ 256 +
             0xd9c996fc99374e7c1c8243abf0144d9b255255d8c06c5ced67b4d9a7b365ac7c)),
          (0x77bc40a37be1de5dedf5d621ad4e34146c3 * 2 ^ 256 +
            0xb5e0a3f39ab236ace7b58538ece8a23738baa5fe97a812b12e2a5f5fccee6270)),
        (2 ^ 95,
          ((0x3ea0a42a6117f7a3e508f89c8d116d04b9f * 2 ^ 256 +
             0x2fb65471ae84b503251afc6e6c8ec6361488945f67d601559525d562e1ccc3ef),
           (0x302873b013d2a4805121bb7a71462a86537 * 2 ^ 256 +
             0x74bad6091ca8dfac3a0c507e106ec692d8577fecb8a97b88b430a5f456bd8818),
           (0x15b9958a9a526f1fd014d923513bc8a8a08 * 2 ^ 256 +
             0xc29d7b5bb6cc3d32ceaf2710f5c6024e002b5db2e57fc8521f1d084a465ca126)),
          (0x41b7e7856e781ae91cc60ca9e9d5efadc73 * 2 ^ 256 +
            0x37b6360cb45ed4a3b74608385c62d3d762913cd27b46750776e83b09090cdda2)),
        (2 ^ 63,
          ((0x7c0d245c9c1510dbdcc2c49ee2cc8e85594 * 2 ^ 256 +
             0xa1973eb980174bd37b1f58223fb4baeac4ef97f81e0317fa645a2cd3521e05fc),
           (0x5ee29495a72563ef03af54a98e48bc765e6 * 2 ^ 256 +
             0x865b05acde0cc228f59a6d0f873786f871bbb5a81f53310b640f19f5a602737),
           (0x3441256055e7bac95ae800cd75fa6a955d2 * 2 ^ 256 +
             0xcd57a122bfd152be42f166898ad01167c50e2b0b46439660382f5638eeb47643)),
          (0x39b532eff1221490642d04ed1b5d7820cde * 2 ^ 256 +
            0xbf0a2887a5976d45923df4dfc2c80542f6f86dcb88032743475e3a8676cd47cc)),
        (2 ^ 31,
          ((0x9ce5ecdd334a12fef7579d9dbfcbbe2ad41 * 2 ^ 256 +
             0x8fdf1983132de71a18a0efa837a20f2e781fc220a51b4325a18732213f9152f4),
           (0x49fff54af2c15bd9174162c232b2cb0978b * 2 ^ 256 +
             0xfd00acb026dc5efcb93160e8dcc86c5699a0f1c50933acb05a35cbf2589a0d41),
           (0x9f0e5485adf7d8e833dbdd8314218feeca2 * 2 ^ 256 +
             0x3cd1046186b31195b7a4871dd03e0c45fde8371e18affba9bc3e5278083888af)),
          (0x9c19138577ab3105cb07e8cd00d6eef44d0 * 2 ^ 256 +
            0x14dbd790b4848f9b1b915780e78d7e7c81dde6495f81b9ba87f4165995f7292f))
      ] := by
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact jacSafeLen_certifies_prime
    (b := (0x976b47d3998dd9e3ed4923edcb5d430d134 * 2 ^ 256 +
        0xfd60d71ffaa4716e9c56493a61dc73d01b44cd4917d8d63c84a44a450ac90ce8))
    (s := 347663412035564658070659063744576355407094787933035295102498)
    (t := 1179259788232541503496327436941) (len := 11) _ rfl (by norm_num) (by norm_num)
    (by norm_num) (by decide) m511N_step_5_prime (by norm_num) (by norm_num) (by norm_num)
    (by rw [← pow_add]; congr 1)
    (by rw [show (11 + 1) * 2 ^ 5 = 255 + 129 from rfl, pow_add]; norm_num)
    (by norm_num) hcert

private theorem m511N_step_3_prime :
    Nat.Prime (0xa160b4866f812d5d8674ff7be1b11f59ea44e548 * 2 ^ 256 +
        0x23b98700feafddc01a92c50ac4674268751903335fa0c5d4e28be890b1b6f1a3) := by
  have hcert : StepChain
      (repeatPow2 5 (jacSafeStep
        (0xa160b4866f812d5d8674ff7be1b11f59ea44e548 * 2 ^ 256 +
          0x23b98700feafddc01a92c50ac4674268751903335fa0c5d4e28be890b1b6f1a3)
        (0x6c6c0c5668cdfb15454a110d953c2055f310244d * 2 ^ 256 +
          0x302a0aaa7d0373049778e90c98bed676216cd802971402cef6224247f417a1ae)
        (0x891e08f1ba61e0dba8f1d3a8eb7450ebad91cff * 2 ^ 256 +
          0xde9e109f3622d1078fcb87118f208fc019c69f0b8d73e5e915aa56a650018db1)
        (0x23e2e47c258a046ce2f43ffcc2d7e0eabfb068f7 * 2 ^ 256 +
          0x3b07ec21bfe5116be19344edf24475fb41e586dbb98b7411ec84afb17a1b99e2)
        (0xbfb9b3fd63b9b29ca4e97a5b7bbb6eed58f * 2 ^ 256 +
          0x53af2567be5899f10426222b713b92a03eb33157924d13e2850b349572d49b5)))
      (fun st =>
        st.2.1.2.2 % (0xa160b4866f812d5d8674ff7be1b11f59ea44e548 * 2 ^ 256 +
            0x23b98700feafddc01a92c50ac4674268751903335fa0c5d4e28be890b1b6f1a3) = 0 ∧
        st.2.2 = (0x381be5f3673f39457000108d55195dff143ea027 * 2 ^ 256 +
            0x57476b814076736f44afef27bb124bf9b69f18a1a940799dc89b4786538fa34a))
      ((2 ^ 255 * 2 ^ 160), (0, 1, 0),
        1 % (0xa160b4866f812d5d8674ff7be1b11f59ea44e548 * 2 ^ 256 +
            0x23b98700feafddc01a92c50ac4674268751903335fa0c5d4e28be890b1b6f1a3))
      [
        ((2 ^ 255 * 2 ^ 128),
          ((0x22ce93b007ebf8ed18ad99b665b0a7de8c54a257 * 2 ^ 256 +
             0x9869dcaa94a7ccc022753a008e00cfda42c6769ef915d6c34cf981fba0167cd3),
           (0x77a12abfe8d8fd8bfd954fdfe87dbdb84368df91 * 2 ^ 256 +
             0x1b978d8737cda10cf8e412b94c007f419d744821b0dd135afdde3826d6647766),
           (0xa00a849c3d59433edaaee70ed2010df3fddf5282 * 2 ^ 256 +
             0x7624eadaabac4089afa74aa6e1a1294add77171d5b72fad6a43f16f0f5fe1219)),
          (0x19fc461b0c45a75b0dd284916ca596c3c2a33813 * 2 ^ 256 +
            0xfd0e1c9f191d79c9d1f68fa7a3d6c9a1747e3ae9e6dbd3bbe1df9b47d18b5f67)),
        ((2 ^ 255 * 2 ^ 96),
          ((0x19e5086f7a11c536cd957a930d8d0ce12ddb1001 * 2 ^ 256 +
             0x3550f78fbabf2a0ba138ae7d4a7e9505e9ef80d993dd8c8f62057d2425465e36),
           (0x1d35e42d5ec1b8163f26a0ba82942f4056574031 * 2 ^ 256 +
             0xdb256c7c388b580cfbd7821d77cad39dfc2f8bda4e0f114cbe725c186b6b8252),
           (0x15ddd464e7e6c888d28dae0c77f824463f3e2784 * 2 ^ 256 +
             0xc34be9ce951a32f9835349edbbf0003d8b50e953b09112e5501464bc99882819)),
          (0x5823a0015d6d841ee47a5aec16f19725bd8d381d * 2 ^ 256 +
            0x1f1a1d18a4e6bf6729fee160bd39e7fd21e5de13fae3bafef1506da7adcfebc9)),
        ((2 ^ 255 * 2 ^ 64),
          ((0x5519d47fb1eb65a9d36e2280c1a178eb0262a40b * 2 ^ 256 +
             0x59b4ce0ef6adc716c56863ca8a8c1f637d7288357c54d92e262cd7c126f66790),
           (0x9967021e4f56425f0eba534666a492b708ecfb0f * 2 ^ 256 +
             0x748a3c0e8e5eaf3d2eb91526b0d6fa3410504dad4f0c14131aa76b7e40926345),
           (0x47904a21b476429b2ed14d9c4671124f10865d73 * 2 ^ 256 +
             0x41e1a1a19e2c6371a59c164fd6e71ee113009c044bcf76d82dbc11baa3f8348f)),
          (0x1175bbde71b8de3f1e0f0c1f137225693dc63679 * 2 ^ 256 +
            0x69762b6e68f8d7a3d48f51d008f5bc02e2c4ac25409bcaa67b0ca16097066637)),
        ((2 ^ 255 * 2 ^ 32),
          ((0x5e144ce7c348a0256a38507d77c4d6a58149f75a * 2 ^ 256 +
             0xe304362a83430c7f1994b94eb327d59b44918de6cb8d604a82d675b3c28f593b),
           (0x9be22bc116138fd8a8acbf903aa0da9aae5c2de3 * 2 ^ 256 +
             0x3482ab02a9bd9d00a5cf7a3c186e8505739aebcf7dbca4851f93b2cb707a62a3),
           (0x896410f364d7c1fe0c4fcca6081d81cc5e99b68d * 2 ^ 256 +
             0x3d262ba65fd2d378ef8766d553b9391251109e824e4154c97d9ed10b5bd70582)),
          (0x4e4c7b67e75b88c1ebe0f42c0c5a91189bc7c080 * 2 ^ 256 +
            0x8acd637e16f8e1c398b06de69a7f26cf3707185761c6cbb4fe37fa136d27d6ba)),
        (2 ^ 255,
          ((0x18f119880450d2a249be4b218aa356ea6add0f71 * 2 ^ 256 +
             0x5e254db2eb581b3bec4445889dbd61a864713a28ceaf90163b0418bc40f65648),
           (0x3b4b959fc281713026b86e5ac8b01248fb54921 * 2 ^ 256 +
             0xa2f6f54b4227c6382314caa26cec34e7192dcbff7bf46189e5fa8b9de356da99),
           (0x6cb1cd6336caf599c434285ac4908b536ea2f9b8 * 2 ^ 256 +
             0xdb9e45b63c0b1dac6205f9fa39cb3668e52c1daca4b0ff198d5285fb7f36d06f)),
          (0x86fdb506c8e37c5a5aea29079a98e1ff849c81c1 * 2 ^ 256 +
            0x4206844f416c60448ecabefcf734437b7e9bdc100cd2e8a59f82c029633dba5e)),
        (2 ^ 223,
          ((0x2c6d51d095846a6123b008ff1c588076d289bd54 * 2 ^ 256 +
             0x71707d47792e7996533392e53217b2a4410a7fbecc51de352455836053a1dce2),
           (0x3a8be76e9d7ae2d459c30d786b681905b1df3a61 * 2 ^ 256 +
             0xb23059e6a5137ff9db3375c88ffc02d2fc9c29e59613c23f280ce19e87b585a3),
           (0xe2cbdc30a16e398ae6194f7a71e742494b8f510 * 2 ^ 256 +
             0x280c8edf0f396d4021acca9bf2fcd919d7b37e03fa227f523d822a76d1fb7781)),
          (0x476c7431d5c3a4f890b683e5ce558424e44276f1 * 2 ^ 256 +
            0xb781300bff655898c2aa5a2f61bcdcefb48f4e62ef11fefb428760fc000df2af)),
        (2 ^ 191,
          ((0x49807ccbb1e12d0bb42798b50aac550dd84ba23a * 2 ^ 256 +
             0x67375ef0a0d034cbe6ebac5fa500cb1fe45df6ce08db627e03934de62703ffbb),
           (0x69a9615f6b4c0eb8c28bfe48a5cf176978a403a6 * 2 ^ 256 +
             0x1723b4804a16dfffbf1445e6cba6b10f705b09de49b53dfc4cbbceebdfa5e533),
           (0x76f7c76ef111e59f80623ec3f5292682f3d1de67 * 2 ^ 256 +
             0xa236ef374ae2a373e26cc2e59eb10b1e51adbad93870b7b07f3fe3fd74c16025)),
          (0x6fdebf59d273de6905327f5b3abd5d5cc1a5a35c * 2 ^ 256 +
            0x43a0aee263d3f5dafd269df3d01b486c2373e64917fc1faa1cd4be828ca275d)),
        (2 ^ 159,
          ((0x357d0fc8dde9f47e1c76eaf63712e81ca05ed9c0 * 2 ^ 256 +
             0xd77899169f9ce9af496aa50c0f1d5a792882e4dba25ab3eab0b4f23fce550860),
           (0x334e42f7c125f73af771aebfe76fd6db884bb155 * 2 ^ 256 +
             0x1a88212b8dcc76f044a393c6909f4680cc0f7e553328760887f507d12f0c8fb8),
           (0x754d39a400b8a700352be6c6c7eb4ccede945d09 * 2 ^ 256 +
             0xecc42ba6ee27c907f207cd8a5596e67be1e5c38abb89088640c87ff0e01d5daa)),
          (0x52db09afe8676d3a2500ee2c86b7ce7acbcbd16d * 2 ^ 256 +
            0x9076348a10cdc0921ed0f2aa27886bcd538eef30f388a887c16efcc0e60f9539)),
        (2 ^ 127,
          ((0x9883a4d211cb8e7f820de47887f8ff4788ff03f2 * 2 ^ 256 +
             0x945f871a34be8252c6861e96ade573d8dfadb4748325ad74df237dadbc768c46),
           (0x79b48ac877e127e2dafc6b205ae00e3092e1fbc0 * 2 ^ 256 +
             0xaebbb03f6c95162c4f70dd7a1c3cab55db7a43408225eabd229b061908782630),
           (0x17648da0417af87d944baffce7ec761f4c35e532 * 2 ^ 256 +
             0xe081f373954fdaa5410fe9e66a36e3c7824b999ea2d02c1584ce6b5568bfb353)),
          (0x3839b1123cf4f954f44963ce85d56b23850b644a * 2 ^ 256 +
            0xd63ce1ebe8e417c30128873c69c59c77fa6a94bde333c562bcb3d44fa401aebd)),
        (2 ^ 95,
          ((0x1cd0c492567013b96b16f407f46aef4a5220e97c * 2 ^ 256 +
             0xf320f339402e473a5bb73a1c1d0a9b301a3ab704912cee0c5482423c08c85a69),
           (0x453124d943ea7a086a162dece545fc09093cbae4 * 2 ^ 256 +
             0x3262d92a9f1064e2a871c640e6e28de49138676d95db5fe7e4b8b5533a0e4774),
           (0x6ba0909b8373a3c99fe256dbca8494013c1caf34 * 2 ^ 256 +
             0x46d86a3eee2483db0a09cdf7adad4bf1ae2889d3850d6c9ce5bc742fac836a45)),
          (0xcf33670c8e7d408463a91e00e1a455c2e1d2a89 * 2 ^ 256 +
            0xdeec409c6c927fcb659dc14f4fd6c67ff2f2feb236224a72dcb87abde57767ed)),
        (2 ^ 63,
          ((0xa6fbcb16df9b75849060cdb8d774fea05674d73 * 2 ^ 256 +
             0x94f88fd7cb7215d695b2ce703e42d75c2d3b50abcfe8beb9eaa94962820ae307),
           (0x67290d65f20fd77edf051e7004aeabfb8266105b * 2 ^ 256 +
             0x5b787997d4890b9013cd747a4e34eaec2498d43f277dce54cf9d458b4b09f7f7),
           (0x4fff7dbc0d1d569b6d9b5386917149b9f88f92d0 * 2 ^ 256 +
             0x5d35ab69f342923c7b8d7ee9705d428e32c7e3cd582b823a8c0e3cebfee45db1)),
          (0x9dfee73d7d589ec5db24f02a99f094934515924c * 2 ^ 256 +
            0xac721c7b58b8f18df10eb50cfe9ed5a698b80ee9f84636ef0ced0defe257c72c)),
        (2 ^ 31,
          ((0x122a3280c0ba344472b54f071aad0fb3e49e8c2d * 2 ^ 256 +
             0x359f1560aa2c8492b664d7b96b198fc4d5ae93b14a2d52f0f279a3187be49a69),
           (0x771bd491a242d8f6ae971db4365a3f11b26a9547 * 2 ^ 256 +
             0x96d5be6b0a9cab154d5092bba897113cc556f3e27da8bebd967fcf232004570c),
           (0x800820d4f45808c711e1402add201b3911a503de * 2 ^ 256 +
             0xb4918a49081307d6303443c8499fe4ac7d0f3fad69e975fdfdaa19adb6d19cea)),
          (0x13c2f8985e8eb3beac18b2941b34885a51036b7d * 2 ^ 256 +
            0x3ff8ea66c3f93c5657e5547d066e54b844f379336786d5afd481ec358dd49b9b))
      ] := by
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact jacSafeLen_certifies_prime
    (b := (0x7e12ef1115b4612d5b030b3259632001f021b9f6 * 2 ^ 256 +
        0x2c048971fd924143188187b6a74c4fc6e7fb9112d9ed992644f02460334cbc55))
    (s := 326618627614842041585681601886748182550460954724688183117496687)
    (t := 36145186546196827815628776840316) (len := 12) _ rfl (by norm_num) (by norm_num)
    (by norm_num) (by decide) m511N_step_4_prime (by norm_num) (by norm_num) (by norm_num)
    (by rw [← pow_add]; congr 1)
    (by rw [show (12 + 1) * 2 ^ 5 = 255 + 161 from rfl, pow_add]; norm_num)
    (by norm_num) hcert

private theorem m511N_step_2_prime :
    Nat.Prime (0x104764b04a01271a6db88b78aa723c2bb6a95afd35d2f72d375 * 2 ^ 256 +
        0x7f7fb154b1f65b08447b3720d29ca54228210602c7fd556f5ba33390f77bfc8b) := by
  have hcert : StepChain
      (repeatPow2 5 (jacSafeStep
        (0x104764b04a01271a6db88b78aa723c2bb6a95afd35d2f72d375 * 2 ^ 256 +
          0x7f7fb154b1f65b08447b3720d29ca54228210602c7fd556f5ba33390f77bfc8b)
        (0xa7a1a61ab5b22df7eef98aedf152b5ef5c6bec5cc11e7f3cf * 2 ^ 256 +
          0x12aa20247af23bcc30efc0fa66fc9083e266340218495525bd817663d72d5271)
        (0x263c24a98ff9fd99e4f9c3888489668959fa39ae82cbf024a8 * 2 ^ 256 +
          0xb2e8a3414923635f9f3a1fad20959157011e581316f47a556b9c0265d556df7d)
        (0x819973e4f9b8efeafd6fd2f48c9183db8e4a5d26f611a2a512 * 2 ^ 256 +
          0x569fefdad8b50827f30af7c6fdbb8e59e3ebf6661927b2e86c4db319ba51b8aa)
        (0xa160b4866f812d5d8674ff7be1b11f59ea44e548 * 2 ^ 256 +
          0x23b98700feafddc01a92c50ac4674268751903335fa0c5d4e28be890b1b6f1a3)))
      (fun st =>
        st.2.1.2.2 % (0x104764b04a01271a6db88b78aa723c2bb6a95afd35d2f72d375 * 2 ^ 256 +
            0x7f7fb154b1f65b08447b3720d29ca54228210602c7fd556f5ba33390f77bfc8b) = 0 ∧
        st.2.2 = (0x6c10b916251b8c5205326004de4df3a16fb4858d4b60b637d2 * 2 ^ 256 +
            0x9a75f02156147ee8d6676d955ede67014ed029d7c3698a30d034a1bff7adc45e))
      ((2 ^ 255 * 2 ^ 160), (0, 1, 0),
        1 % (0x104764b04a01271a6db88b78aa723c2bb6a95afd35d2f72d375 * 2 ^ 256 +
            0x7f7fb154b1f65b08447b3720d29ca54228210602c7fd556f5ba33390f77bfc8b))
      [
        ((2 ^ 255 * 2 ^ 128),
          ((0xa9f712c3f2e442cd257ea87acf89650beec53b2e8dfb65de50 * 2 ^ 256 +
             0x5d6a2afc333a0d4f737c481f4478140f5ee9ff0fe777d53ff1e0f7bd3349d8e4),
           (0x272d215fbfe2fb791df3c897c007642d0d94fbb9154f6a718f * 2 ^ 256 +
             0xd5364dee810f3e83bf89bc707078b2ec3e765397e53a7546d3198372f456a428),
           (0x16fc5684a4637ce912d12923ac6e4f8d44dbcb6988fdecf339 * 2 ^ 256 +
             0xb3fa52de706b996ecc0b56223db153928abcfcf974e3040cf8920416a1ddbca7)),
          (0x698c89cc687319cb6639b8c86f9e86aab5251b76387b716bb8 * 2 ^ 256 +
            0x444fc697c1f6ed2524d49cc9974cd4b578d36f9d29b69bb7ac1c4d791542620c)),
        ((2 ^ 255 * 2 ^ 96),
          ((0xb4b62112ddea2e084547fd42bfe596002dc7c167b66c2d9959 * 2 ^ 256 +
             0xb12cabdc047845142c79765006ecf55044fbe3801128094494930786d2292f38),
           (0xf0aec123767be4a660dea0d759490acfbde79b2afaef74fea6 * 2 ^ 256 +
             0x1a96d9b20287058df0e7cf5ec1872b2357447b593c16e112aad73b8db7f45367),
           (0x25dd9c3b1c91e6a249f3c8d16f910e0b92787eaee736b00eb8 * 2 ^ 256 +
             0xdf98c4adcfca4f108af5af0831a8926f677af35b30c5eb78e4cef1b42454c517)),
          (0x445d20a91cef20b7069eeeb857ae98f6bc376f540edb38be3f * 2 ^ 256 +
            0xeb139189324c6fb8bc2073e8239b9d850c1ecde50d9cee9c97099d3b5007c603)),
        ((2 ^ 255 * 2 ^ 64),
          ((0x37c048649a1382df40a188a5419c646bda75f73df43b9990d6 * 2 ^ 256 +
             0x67573d949a03d759b6f0ac7cbb65db57ca1b2829cfcacfb1fc2cc3b785ca2e26),
           (0x82ace46f46ec12a5e80c53aab92df8185c5d4a5407d423dbfc * 2 ^ 256 +
             0x5afcf6564ae3ae7c79840ce5a3d0c27e8e5b6d2933bdcfac719534a8a1d3964d),
           (0x84e650103a531a579067f68e07bd2a1ac42ad62aec2a7a8687 * 2 ^ 256 +
             0x6e60d0e49ffddaea2e46b84fb75c32d2d1905c6f3df3d05704f7a28ae2cdf280)),
          (0xee336edafe476ced2da6ccb6334b5c90943ce9473792d2046d * 2 ^ 256 +
            0xad87b023f4cf180f61401c356022d4340e102eda59a3fc4e9d9482a7f0167ea)),
        ((2 ^ 255 * 2 ^ 32),
          ((0xf42d74bca64a455bb6de4815affd208e98c9fe63c1b8991f87 * 2 ^ 256 +
             0xf2752d75119d40cb0b8a9d7663da43fb955c83e58c3ac038a0d9569a18d6feaa),
           (0x9f4a83524824096d3645b9e918221feebaf7bbd99f6781ab3d * 2 ^ 256 +
             0x3df0d284a76a85897bede9e005dcacf2f62026cefefaa8488b89c916490fe032),
           (0x183063f32bdcf1f9d94f0697b663f81f77755f5c063e648af0 * 2 ^ 256 +
             0xcf692d4745e564d6ea2a4a8e36ac150f3ebbfdb3aa477f7ba3db82e03c88c438)),
          (0xc553adf458b9899519e040dbfa3bf9538b8b8c26a3922e85ff * 2 ^ 256 +
            0xa4d0f0d4a176d45c9b9a53d7d1fd0b924d24894c8d24fbb5d1fe5eb6b483cb94)),
        (2 ^ 255,
          ((0xa1fa13b7da71bbde99e0771204584a8e561ae1a774d2e7fc9d * 2 ^ 256 +
             0xd7350bab970f88244050fa4fe11b01d63eacfe5a85d48bae9c8a3fd46858ff99),
           (0x7c93a75a192810af8fd7af705a5fed587b396d4413194882b6 * 2 ^ 256 +
             0xf38833e9c1e21f37ee4d76ec1774c7a240b4d6c55882db8d85d5053e88c0cd75),
           (0x199a86fb3b1c889477ee2d5ef8b47b60d6d8463e8e40d60600 * 2 ^ 256 +
             0x436b36c8234acfe04ac1f6a5622e858be42ef758488986e423fca63208752fe5)),
          (0xa71a8a94cde84ffb0d9642a249bcb031d9d34eefe4aa312ce6 * 2 ^ 256 +
            0x1a3decd626b746a517d35992388b2de8ee1f2ad78c6dd37d62ea516d79652528)),
        (2 ^ 223,
          ((0xdb77f13ed3b22a03878288c74e1de03cbc12713cda1be70e05 * 2 ^ 256 +
             0xa8e9f89e9c7c917485bdd2437e0bd8a7dc91df4f7abd45d55a5554eb99d1063e),
           (0x5958e198a21afac054155ec84517b4b39f69ef7d2e7a34498c * 2 ^ 256 +
             0x78245bb83971354355f416e8583c26516108ad0d98e14609b3bb54c61b9004dc),
           (0x1e56e6eb7749884a49d5cd95eba335eae8cc8247bd45c07c6b * 2 ^ 256 +
             0x622a05219a591e328ebc501637fb18fe76837915c0fd7d5e3d426cd8cee58fa2)),
          (0x99e5f8faf4e912436d50f92c512e2d25ca0a65697f91188f50 * 2 ^ 256 +
            0xa1b80241b91ba889a7469618444c420bb2284a35bf3e3250a3aab623b132f84e)),
        (2 ^ 191,
          ((0x9ca5d22dfd38314830064f375da3f1345cc020aecbaaeaff55 * 2 ^ 256 +
             0x2657b5f1e6961080a4227f63c2bb875a011c41fbcb044fe5385f102303ff028b),
           (0x9d90b4c796a47eb691b38ef996f0a24c8e28d33a47029d753a * 2 ^ 256 +
             0x6b1e1f52833d31f5ddbf554e22c938525037704525c2edbfc08bf43bb21e0238),
           (0xe4542e4bb39ca529638ff1534b63b09f9c46266bf6275eaa4f * 2 ^ 256 +
             0x879866fae40f536d09a68d49c39d80a51e51b6f7ad137a59eb126dea2fdc019e)),
          (0xcd104b4167d011a214c95d37ef3d288938f8eee7af0f68f273 * 2 ^ 256 +
            0xcaab8dbb4bee9e2f6d737ed34e49c1be70ee8402a3d3d7c660b78a051f665d)),
        (2 ^ 159,
          ((0x30fada9b6963d9edd9e4ff502ac32729bfdcb44f18166f8ba0 * 2 ^ 256 +
             0xeaf26b200d53e13896f20cbc830ffede5a1842e8b446f937e96f77d311727be0),
           (0xe2f06e64a7dad99a7de61b0b8cb9f43d7d4c33ab876c625187 * 2 ^ 256 +
             0x74daae06d6a80a33e51f34085d067931371701b2de038e16dd586ce08efda171),
           (0x2a768598a703ea394d0a82ed1f705367d45ce4394ad7c620aa * 2 ^ 256 +
             0xc9671804ec11399e35a4d0bc843e35bf5e6393b508df3e8a92bac584862c11f3)),
          (0x47c5458c08ea02723b725bab1b216c6e8966fbd8a088636d96 * 2 ^ 256 +
            0xc8ba1d952e1d22501593f44f96ca382556b024562534230d1f016e734feb5214)),
        (2 ^ 127,
          ((0xd8c994296acf1f2034a7e5407d499722eb62a8727ab8a25f7d * 2 ^ 256 +
             0xbc51e745013323551c82c3526a9e20f54fd1f130daf2e0330a83b53c34ff3a8e),
           (0x96705426c94d9bf3040ad9029e966f953eb1e6792a4806183a * 2 ^ 256 +
             0x3a07e4e4dbce3b15654ca6ff169a3d705d50bbaed930a2214f0ef45c390ca32f),
           (0x84244ef4f529bf7162ebbc92a16194b0573cb5a59834e02bc7 * 2 ^ 256 +
             0xadc2ff481a571fc9a4c575e85bbcbb3d58c04b2c2d5a6ab929d2f6fea2000241)),
          (0x9d6021605b3c8c4dc80a5e3e55c796623f95a159c1734f59b9 * 2 ^ 256 +
            0x2fc4b864cc28a9605671105154d93a4b049223e1c7041137c78dab55b4e9f370)),
        (2 ^ 95,
          ((0x72ee244427ff9cc0b9feb728e465b47bb9ac78bf250efd7c0e * 2 ^ 256 +
             0x4d6fa85b09436db10d5a41a5c0d3580e679f33a8f1491cf2d698e852f5b4f266),
           (0xbca1d60f9e19a5e07e7cc6f4f3aec0ab8e19eb5463ea70e63d * 2 ^ 256 +
             0xa866d2d43a5e9bbd38502fc94f95e37eea1cf7625e8895bf82a1af05b94f44d),
           (0xc21b5d6af8ae86ad3599497c2fe96bd28565bb03f20479d57f * 2 ^ 256 +
             0x5f2836bd579b77301ffabbe6c56898c5f86ccd7065a8796a895dcbc8851f3261)),
          (0x6a076d3e7a345b85b1c07d54192aa0360b5912f8a851e949d0 * 2 ^ 256 +
            0xa0c8a9987f377ab96ec0f8de72a84bc6e48866d784a02c564b890f46ad4eb77e)),
        (2 ^ 63,
          ((0x79b46f094936d3dac94bb0f72d0953e39e459b88efe11f49fa * 2 ^ 256 +
             0xcf02b8b0961e32ad72d4de9d6d8ceb44f2e0ccf14e3769572b4236ebe1cd2f99),
           (0x1003dc262b1a92b902d6bb8d03564e84424e9ec4051bc846004 * 2 ^ 256 +
             0x34003de26b64787695cce75892c12d31d07d12ec570115d531e0ac63505a2457),
           (0xcd30fca0b3de7c60d465bc20fe390dddf925ea60030354346 * 2 ^ 256 +
             0x98fae968cbe48d447d539127a73dd6bbf2048876a56facc7f39c3e9cc6c25177)),
          (0x7e43f274c11c63d7ba626e248a5346ddede106bfb39d8fe291 * 2 ^ 256 +
            0x17f329ac673c42b1ddb061974acd7d8b1e54dc20463575093eedf32b8acbe503)),
        (2 ^ 31,
          ((0x94ec9c897df898e8e4f975e16730c92073ab4c14414760077a * 2 ^ 256 +
             0x69e58e8dd6a4fd453c3bf913c7d7636e2a85e29cc7a16eedb89e6d54743c3062),
           (0xefebe4192e017812c8ffe8640bc21ae0bbdddc2e0820f05c38 * 2 ^ 256 +
             0xf419428033bd0409eab45afff0755e7f1700adf316e4b533048e138301b0a846),
           (0x212ff7f1b02f714494893f79767803dbc113566170fa068443 * 2 ^ 256 +
             0x53df4b53b3666bd80f0256235b13b9b03707c5ab3451ac8376c7207c871eef3f)),
          (0xafea02800ac19c0ed4ac18429741be4f223df4d903c9c0e6ac * 2 ^ 256 +
            0xf1e2dde2746e866b013327d2fb7586c02e97da1df9826b640239183ee455bb0))
      ] := by
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact jacSafeLen_certifies_prime
    (b := (0xdf8232ce47983d4a93f763e7ec6e47e9d08fe5d1017dfefbe * 2 ^ 256 +
        0xc38d8030a3eda510413fabf88950c0afd88845582061c6dcfcac9dda743c6dec))
    (s := 0x10238ade04b559db2b7ab715dd111da384c45578049a5c59cf096b875d)
    (t := 41718207227053190612943667328276179) (len := 12) _ rfl (by norm_num) (by norm_num)
    (by norm_num) (by decide) m511N_step_3_prime (by norm_num) (by norm_num) (by norm_num)
    (by rw [← pow_add]; congr 1)
    (by rw [show (12 + 1) * 2 ^ 5 = 255 + 161 from rfl, pow_add]; norm_num)
    (by norm_num) hcert

private theorem m511N_step_1_prime :
    Nat.Prime (0x189337019d88237f06b94314c61779d3e1bd43eb16dc1dc313775dc * 2 ^ 256 +
        0xcdbd437ad40948d931f531648ae255beb05d87c8498c3b7399a74191d192afa3) := by
  have hcert : StepChain
      (repeatPow2 5 (jacSafeStep
        (0x189337019d88237f06b94314c61779d3e1bd43eb16dc1dc313775dc * 2 ^ 256 +
          0xcdbd437ad40948d931f531648ae255beb05d87c8498c3b7399a74191d192afa3)
        (0xb193cce22c775e0ecf04f1463455f05fc1769e9b11116d5bf86851 * 2 ^ 256 +
          0xb3f24414e4e5d40b5b6932c39a8eb767342f49deedac37f0d04b3b5d92ff4139)
        (0xf98732d1c810290bc9a2be0dcf053b7ad138cada21cbe38bca9893 * 2 ^ 256 +
          0xa4b8425d2d6b7129573682de0169842fdd5257c333011c79df56f4d309996202)
        (0x22b814e8d3c630df2c2907497c765287bd415e7cc24e93271c0fe8 * 2 ^ 256 +
          0x412c4ccd7f23a22bc5b7671cf1fb3079eeef6d93accda5ae81ad987d45db6278)
        (0x104764b04a01271a6db88b78aa723c2bb6a95afd35d2f72d375 * 2 ^ 256 +
          0x7f7fb154b1f65b08447b3720d29ca54228210602c7fd556f5ba33390f77bfc8b)))
      (fun st =>
        st.2.1.2.2 % (0x189337019d88237f06b94314c61779d3e1bd43eb16dc1dc313775dc * 2 ^ 256 +
            0xcdbd437ad40948d931f531648ae255beb05d87c8498c3b7399a74191d192afa3) = 0 ∧
        st.2.2 = (0x85c4bf4c020b223e48c6da02b471ba06934980599c73c96c533f9c * 2 ^ 256 +
            0xdf2c6fc47fc09d8e80201ca98673599c8dc474bfa2ca5e874a29fde851c46213))
      ((2 ^ 255 * 2 ^ 224), (0, 1, 0),
        1 % (0x189337019d88237f06b94314c61779d3e1bd43eb16dc1dc313775dc * 2 ^ 256 +
            0xcdbd437ad40948d931f531648ae255beb05d87c8498c3b7399a74191d192afa3))
      [
        ((2 ^ 255 * 2 ^ 192),
          ((0x177387265277579c9ae2ee313e82df90038c4efd8c794951b6390b1 * 2 ^ 256 +
             0x78da123e2a9fc97e9e4caee3e40e93a8893c9c67066ecb968a38a14b74a471fc),
           (0xbc2f94ea37211112769c409e7ea66c67e3b7c62bc8d14c6785459e * 2 ^ 256 +
             0xe78a2ee01970033c8fb7a5ce712f043fdd4923bbb41a654316a7fd63f0dd163d),
           (0x43b2f5896e797222fd0a5c17a398762828f9425e28bbc9a4cf8633 * 2 ^ 256 +
             0x8815e945f54fa3f41baac3a5f652854fef2b6e115df018277943d8ae9bddc997)),
          (0x651167899cffc4de343452cbab047705f895a919394b3704779307 * 2 ^ 256 +
            0x65713e27cef76fc1a5ae30ebf72b836a5fb3b82e44a2248851daa05d322f3703)),
        ((2 ^ 255 * 2 ^ 160),
          ((0x847be9750608815f8310e2d466c4730c73dc2f61a5ecb3ecc50022 * 2 ^ 256 +
             0x6cab371ece9a03a4885c479b155fef4b750001740a2f6997734690a0d79a41e8),
           (0x137c7d15643e7aad809d3e25bb30207815d2d9f5fb702c96a0819d6 * 2 ^ 256 +
             0xca3622e4a6defecc4aae9820954a4a41212555849a532c9d91a1ad16e51d55cf),
           (0x17cbd07be791a952785669b5915a961d2ec7f061f1db28fcebb442a * 2 ^ 256 +
             0x9d063f603c213bb9f3fdc2204659b260ba3f9f1f6512f4b7cbef326f51727c62)),
          (0xf9febd88a819362a0a36a1485cdde12073fa0142eb96147a203204 * 2 ^ 256 +
            0x9252c4860079f0ec4d5ea6927ea22b688fbf6f854a45772932b3bacedde110ae)),
        ((2 ^ 255 * 2 ^ 128),
          ((0x99d45fb0fd3f07bd195b1903d8e779670a47d3b41c5dab48f65230 * 2 ^ 256 +
             0x7bd63894c8b116b3a2e02d2cce1f1bee7331a43ebbeeaf87a33bf3c35d63e68),
           (0x2f71338512f390c0ebecac6bbd21e41551e78e0512ee124dcd7608 * 2 ^ 256 +
             0xd2a790a077f33749958ad22d0842ed1b80e58d10a8b6c8ab932334e6334b130),
           (0x33f2bad5a460901baa92e4448cd6e17a4deca30987afd336a35444 * 2 ^ 256 +
             0x6ba58339ed72db77c0231d6ab5776fa52f650f601b8d66bb94baf32c9cb60e31)),
          (0x16022c656356c4221fcc863318825eedc726b282dffbd770d9aca9e * 2 ^ 256 +
            0xa467b43a79ea0cddd253963c7a8e3b015d3b2ca8e9115a3f971ddc8efddb0162)),
        ((2 ^ 255 * 2 ^ 96),
          ((0xe59ad9c2f316473c7076b16034a739adc19f630061bdbd3196ffb9 * 2 ^ 256 +
             0xf72b038ffaf1cfe31db580c46b668a08ce3520b5a93ebf874526a46b98a28e76),
           (0x13fc9043bd885cc6e0d5fba8f0774f7e050b0927449320fc3a512f * 2 ^ 256 +
             0xc21709f2413bd26fbe3cf918df529f46839659feb1ef2cda1e188d5050fa9ee0),
           (0x461f80f2c1eddbb3aa3952c16dd0bed79da397c5716a98fc2ae2a6 * 2 ^ 256 +
             0x594506fb9a157b8b6ef3b0b3994487aeb4d0e628382195e021b1a2373256b2ed)),
          (0x16d9146d1164e822fa23ca7a25e9affb0ee4feb71824728031dc45e * 2 ^ 256 +
            0x7b4d5da0d4e4ecd07a266ef61ea94ec32a4942dd607f343c327414ace4c62fc1)),
        ((2 ^ 255 * 2 ^ 64),
          ((0x10c91dd666ffcb4652d5e25fc615257b4e49c5f177b658337f759bd * 2 ^ 256 +
             0xd88568526b157c857f3c2b6345c5ad0ebc9d5396757c8c3a2ba36183e6c86b4b),
           (0x11395facaddd74de2a6a440c1d2c07736d14ac22310cfbb79a2183c * 2 ^ 256 +
             0x514be0449d11152dac6804562b540c119e977c61f03c1a86769c016b7d9a4336),
           (0x1497a335ac3afb06ad6db9207c7eae642fa4e73b78f033ab8b1c722 * 2 ^ 256 +
             0x864b5ec11f035de7c0c3b040193a28835d4fc26e44738fc0cb98943e86e01dcc)),
          (0xe4d3397d14669565e2ff737ee49f247ac17b7070e8dd0db76e9ad7 * 2 ^ 256 +
            0x845d0c73cdea216b9be3b8c445bdbdb8b5127cd04d67fc6fd2b97af02ffa260c)),
        ((2 ^ 255 * 2 ^ 32),
          ((0x61afe33d5b396347603f72f20ef6c07a76c9244a746d504782e985 * 2 ^ 256 +
             0xe53c51023816b54988b6965f5128c5a0555b393061c5ab874c53a9dd32e08f94),
           (0xf30124591534b08d58b822aae498a0f8c823d2141d3e4ecb09165a * 2 ^ 256 +
             0xcb23be260c43e6b6c59c76cb2fda62b909670be8449c7ccafcf44a30ac6a5fd),
           (0x7c72f056430802f5fe203f1ca64058e3367507589767e888dab3fc * 2 ^ 256 +
             0x9591e47f0a15d87656d38b2e978c6c928f8fbdab6cb126401addfa305f0cee39)),
          (0x10af55b89d62c0ebdb32207be23a003709d7b657c072242b1f478c * 2 ^ 256 +
            0x6c1521587f1aa917d6fbb80f135b166434df209d15972cdd651946e1d75d2915)),
        (2 ^ 255,
          ((0x14cfa61b5be007048543c08afb226452da5c3c973ab8a57ae1e3d19 * 2 ^ 256 +
             0xe1f8f576f9e85395bfebfbc1d9d39e6b7c7a593ba6166c9f4569c7ddc05c642a),
           (0x1461c5a20e61a56694200d8721929bf3d62f09e5923189c216d9260 * 2 ^ 256 +
             0x2af0e1029bb0912a28cc749de7504eaef2f723040b1caa442383d9125e5bd437),
           (0xa1ab6168d931156a2a7b65390111b5ee4b4bcbc1c63affc85fd377 * 2 ^ 256 +
             0xccfc80588809ce53cdb5abf4a498993b040c6442bd76d6a670c9f8d4f738d8a5)),
          (0x10cd9d8cad1d54f085d7025928cc7b848d87faf0b04003720ea760b * 2 ^ 256 +
            0xe5b6704830f2451d3fee2802e990697c839a15c5d948392863b98cf7b95002aa)),
        (2 ^ 223,
          ((0x1642f960fe327e4fc122f926b0ad3b2c30403482da8da4c7a0b8e95 * 2 ^ 256 +
             0x6cf50c1c1da7fccea63acbe99a2bd52b96d84d27e8407ca3e20e2155b8974eeb),
           (0x9fcc0a354a61b5b5ac09a12cb1b8e6b2cf0253371890c9e4dac5ed * 2 ^ 256 +
             0x43c0fcf78a9cec804781cba6bc41f96278b22f4b4cb9a6b0b47a6cf6f00808bd),
           (0x145fc5c97129fe898ad861da5d2686333eb632b854b5c3035c252d1 * 2 ^ 256 +
             0xd75c650932afe4db9340e089936d3f0e688aeb33a65241d56a1423d01b68b581)),
          (0xdfeec5b6ca3359d5bd05444688b5511b981023640d4ba40e3a4d72 * 2 ^ 256 +
            0x4e80c8b298439438dc4730da3c95c01578575bcbcdac8b2edd2b1055358bddde)),
        (2 ^ 191,
          ((0x2c334407e502f6caff1fcaea76b109927bfe679e295eb2d373da8a * 2 ^ 256 +
             0x3b245e584363b7ac37d0008935160564d591b2c35e6ccc613fb8a533ac4c4931),
           (0x179f9a8dfbfc59bfe3de2d1c9bde183007a2a628b420488c534ce81 * 2 ^ 256 +
             0xe02bd23053bf73caf25ac5e88641a27055281a07c5fbd744116c2199b3ffb6a7),
           (0x4e452a4c76e792c38366e902add408b380dc2a54b14d2f3d9793fb * 2 ^ 256 +
             0x18d13f912b7b192033c18a5f077fb3bcdd400a6799d47101496e99fd0a250638)),
          (0x131425760f9a13e66995bfc50f7dcaea3384635b0c7aa04e4fe94a4 * 2 ^ 256 +
            0xbb4630059cd51839052d12bb7df44f235cf8e1ebc8bdea4b539c8877cc38dff2)),
        (2 ^ 159,
          ((0x767dbbf3e6c2135f81fd538d7a7d529274c910b059ab53b953f4ee * 2 ^ 256 +
             0xff5186450931206bb6052aa88df19655762be794a6c6d3ba0aaa3b96cb3bf71f),
           (0x12af1b86bc34463509f14402414274437758f1602db24209b93224a * 2 ^ 256 +
             0x13478d58cc2cfd0ceac642ddc235220a5d56b0dac8eee5b23144e28eb3efb8c),
           (0x6a30f508561e1c49cc15d595ccf325f3062ee3eb7b9f882c9aceed * 2 ^ 256 +
             0xb95f7501c05b71a343c04072490c98d69e644a430a9d1fb04f974eaea9a253ef)),
          (0x172426e5dba1ff34fa0c947d7c2c8effc26c6ea9431e846d1654028 * 2 ^ 256 +
            0xc7952a8b1ef1f4d203254f41aab5e4b68adeb1160533da230ed024d51aa18541)),
        (2 ^ 127,
          ((0xdf4bfb11c6792c23e8876069e2c917748800f717b0274e73bc6b2a * 2 ^ 256 +
             0x5a17d25a1ef1d88326ec69cad14519113cbfb1ba313c6ea91627be3511cc95d5),
           (0x1351422cfa1aa2b6c1d53dad1f25791e9b04d50659ac223f7d8df98 * 2 ^ 256 +
             0xd9b6482b1d12485795920fe4a9146c976c9ef0c7f5c57ea34ccc19d67609a1a),
           (0x97ee177513c754fd509db6c9e840a0521036c15687a85df532dda0 * 2 ^ 256 +
             0x21013e72796da1684e9cf6a6aeb1d459145198efa51ceaf60e19e4e9b014aad3)),
          (0x23d7ae6e83fe61cd2c5516243ddb55f443bf10950a8de7bed64c90 * 2 ^ 256 +
            0x2fbc5adee0c58e5ecc6033f55e1d8c8429da96e25e5743f60ba8ff0c16fa4746)),
        (2 ^ 95,
          ((0x35b01da85160f2734dfb28ed36f6cf493a392f350bc76cd54a11fa * 2 ^ 256 +
             0xda24db527587c733f043c96d8ad0750c9a3ed9b1ecb145934fd55db1b72848a0),
           (0x116c12f3e0aefcdc1f50a286af7162cf058ed35d9726600e283bd4c * 2 ^ 256 +
             0xc33df0d606ecec8b22cce30326cd500a3081279596263b39a5e5d9e39d36c6e7),
           (0x157782da3b5b50dcb185f5549de3a0c806662d3136e25dd3394dea2 * 2 ^ 256 +
             0x42ce314d9cfbe1ee0b10d1b22ae679dcc491d8d6a950bab22a414432d12bf135)),
          (0x9b3af8b706eb3c60de7bdbb7d2b1d219b4676d0367c011dec09bd2 * 2 ^ 256 +
            0x8bab2e3cd854619d80d858ba06da6baa485f7eaa1b6ae71e1f05eba8544e0768)),
        (2 ^ 63,
          ((0x122d90fba5224e7665e96834926f0f22a115494528b164871d01a95 * 2 ^ 256 +
             0xfd5b9f152cdaee0cba082937e8b6ef698034248b53129cb9ce57a1e5ce772289),
           (0x1645b57ee78d354e0f04c38697bb782d0af20617fc55f15ca3d7a00 * 2 ^ 256 +
             0xedf7a841579376b859c9803bbd58c6618892d76917954638f9d7c6c689ae9d8c),
           (0x14818972aec43eb2b4dfb8ac27f3d9aea147de6e8c2544580c3dbf0 * 2 ^ 256 +
             0x408546f0b35c89f6af36a966f35081283dc6afc38d3296aea01f0208edb250c9)),
          (0x1602513dd77fd1476f3e935eea0d2b3a87a054fe6debb9c21a2e81a * 2 ^ 256 +
            0x8cbc14faa19e0a03af076e7d868130b91330033cb54d23e6b7d89ee001145c12)),
        (2 ^ 31,
          ((0x31ed7867bd40e5150f98d5b01c8bed15cc0201ea54003ddab7ef79 * 2 ^ 256 +
             0xf0d0fd5165b9770339c329bf85f59d3f960e96a0d32513dcc1d47aa1e334580b),
           (0x8ae8f7ee6b7117cba3407168d8f9668e6ab0ae8197c1f71dc717e4 * 2 ^ 256 +
             0x83491b90f9bf148352b5a6ca81200cf98ab48cb934fafdcee2437b0e4046e9d5),
           (0xae0f2393bc0812c09f630f65bd927b99fb93edcfc541f96bf5ca48 * 2 ^ 256 +
             0x443ac2b8bdad8c10d39368dc7be2e62f319df5fa19bc6209d240684d52d7e72f)),
          (0xc5d184d220d04674d80ea9d548ab34e1b8af94be109b18c19c7798 * 2 ^ 256 +
            0x2c7a93f519bb1a37a3313b321a06f08e4880ff07f97bd23b64f0590dcaa151ed))
      ] := by
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact jacSafeLen_certifies_prime
    (b := (0xecc5112d909f2813beb141b2f07295d501f37e2416c1e7254b35c2 * 2 ^ 256 +
        0x454305713132700f248c43af78be49def03f0d293ce59febc0644f276ea9ac4c))
    (s := 0x13d44ca8b8e2e17d2800e1acfd69c654ba60515daeeb0da78f5df8f7630b)
    (t := 739883132460568044113564264794897145) (len := 14) _ rfl (by norm_num) (by norm_num)
    (by norm_num) (by decide) m511N_step_2_prime (by norm_num) (by norm_num) (by norm_num)
    (by rw [← pow_add]; congr 1)
    (by rw [show (14 + 1) * 2 ^ 5 = 255 + 225 from rfl, pow_add]; norm_num)
    (by norm_num) hcert

/-- Pure Lean 4 kernel ECPP primality certificate for `m511N`. -/
theorem m511N_prime : Nat.Prime m511N := by
  have hp_eq : m511N =
      (0x1000000000000000000000000000000000000000000000000000000000000000 * 2 ^ 256 +
        0x17b5feff30c7f5677ab2aeebd13779a2ac125042a6aa10bfa54c15bab76baf1b) := by decide
  rw [hp_eq]
  have hcert : StepChain
      (repeatPow2 5 (jacSafeStep
        (0x1000000000000000000000000000000000000000000000000000000000000000 * 2 ^ 256 +
          0x17b5feff30c7f5677ab2aeebd13779a2ac125042a6aa10bfa54c15bab76baf1b)
        (0x85397829cbc14e5e0a72f05397829cbc14e5e0a72f05397829cbc14e5e0a72f * 2 ^ 256 +
          0x1190584b5577bbcabfda604140784c5c7e1e6dafbf3928102463ad446f208785)
        (0x4dbd8619ba9023208b5b77654f308582bad3bb1982b7924ecea9e1f2d4bf103 * 2 ^ 256 +
          0xdf3d2a56de805800188f18bd9e61f8fae4e1df070780a38512e8490e1508840b)
        (0x70187987e99641efa9fabd52b10deaa57e979fe126551ec758c586ea8c374e * 2 ^ 256 +
          0xfb0c6a3eb61ff76e70c93e998396c9ffd42700f71aadd50da1f933b6aec05ee0)
        (0x189337019d88237f06b94314c61779d3e1bd43eb16dc1dc313775dc * 2 ^ 256 +
          0xcdbd437ad40948d931f531648ae255beb05d87c8498c3b7399a74191d192afa3)))
      (fun st =>
        st.2.1.2.2 % (0x1000000000000000000000000000000000000000000000000000000000000000 * 2 ^ 256 +
            0x17b5feff30c7f5677ab2aeebd13779a2ac125042a6aa10bfa54c15bab76baf1b) = 0 ∧
        st.2.2 = (0x3c205731ab37ddfcb3b0773e1034b89233cf005a8767e666f1e2dfb29525b82 * 2 ^ 256 +
            0x9b226dcfec2f897ff2d092fbb409bd7c8579935e6dbb546410d58e040bb055c))
      ((2 ^ 255 * 2 ^ 224), (0, 1, 0),
        1 % (0x1000000000000000000000000000000000000000000000000000000000000000 * 2 ^ 256 +
            0x17b5feff30c7f5677ab2aeebd13779a2ac125042a6aa10bfa54c15bab76baf1b))
      [
        ((2 ^ 255 * 2 ^ 192),
          ((0xeef8388580b46daa42295aab69a6e882a914ef877442ff2a4a9f5034995f923 * 2 ^ 256 +
             0xa9bf290f8860da40a042c7ee2f04e127dab9c24d2f758db7cb27b3318193d5d3),
           (0x6262ab8a9cf1afb84b4364ffed5b4d12c2fecaa5105762b3364257698ff7645 * 2 ^ 256 +
             0xb383a067c3eb67f096a8c55aec92693e655574e2e088ab659ae79718277a11e7),
           (0xdbf0d24401cdb30f4050a7295b256c76ba67955462ccda32143a90b2d50a1f9 * 2 ^ 256 +
             0xa97e249d566dc31eaea1a0570a0be32fe430a3087216be6da6ddccaead65530a)),
          (0xe5682fb19c13ad5a81fe83638617ff8a6a6df22355add50a805929eeee376b4 * 2 ^ 256 +
            0x536234f4fb1020a5a1307d7698d8b093505557a8c360d7bff75aea9a5179a185)),
        ((2 ^ 255 * 2 ^ 160),
          ((0xe7c5b56ab4495f0b26f2ec349cd01c94933610b20d59f8d485dcaa653eeb307 * 2 ^ 256 +
             0xf710cb62a3955e47e6f6b551966db605950c95a57d8d5f753b7f661535ef21f7),
           (0x8313d21f4a576689889c24c8490c1acf889a45c5873e00b2522a75ffb54ac6b * 2 ^ 256 +
             0xca33ca32267e5ec589ec6cb108379bd8731292be4df519fef230c37848645bf9),
           (0x11527e139261cff1cbcf3ccbf4b4db594b131928c580d50991aa4518bfb9a1a * 2 ^ 256 +
             0xbcfc132737ad355a8d040117b5bedc2afa66da49710dd41dc8f33b522a9a0686)),
          (0xe63e70b15b36ba45fad9e3f2b75f814210c3b23bb672187d463ff59a5c61f55 * 2 ^ 256 +
            0xfea38e0aa5360cf936207fd4482d580610cbacf34c90c55122e3c578fc43bb39)),
        ((2 ^ 255 * 2 ^ 128),
          ((0x8fcd926c19d13f66f98366588e80857d19cccdeddcd6a14ffc54bc7d1dad0fa * 2 ^ 256 +
             0xa83bf2cb9a05bc09245fd1bc049484be6836573887298356e2c78265df293d44),
           (0xf3c37693f28caa0c264786afad80a1a8b5c9dd00c0c83408c8ac51b6e9ed544 * 2 ^ 256 +
             0x4d837e28ca298b717ce8e0bc9c91ec93799d0f8e3578b87950e08bb1791b064),
           (0xd08ef4bfa939c6a5e1633817f05b5f600848536065a5113f3ea94fea76a4a7 * 2 ^ 256 +
             0x2bf6a191e175a82adc2ef0c31882171e81fef24d786c7c73b1189b1e4cc2752)),
          (0x39e39a5e69c46b20f4bac374543f478ae9f8e35175357a4fbcf4081a46edb68 * 2 ^ 256 +
            0xc6b64188c256b1fa441c4564bb7a664b7a73d9ce96641b297b133e984f09767)),
        ((2 ^ 255 * 2 ^ 96),
          ((0x2ecdb7c04c42b3770ac5946938496d7dee7e92e9f06e3a80f4aa70f97a32541 * 2 ^ 256 +
             0x2246bb98fcb7e15d8f765058a77827a986fea81951d03c59ca865ca1cfb1b8bd),
           (0x9af32ae413f7c324a9e8473ea559d935068751b61b51b6ca45e10164e21d9b * 2 ^ 256 +
             0x98d84a62a604cff02831ec3419285e15be281168f511dc5479e0c2ab26a6722d),
           (0x8174feabaf4ffc280117a3e7a1c9ff0690fce5248de52d719d1a330cc5958dc * 2 ^ 256 +
             0x4ad1f2b6c4dd3fefc96410df0e86f709618eb41e103687bf8cc2935dceb3cabc)),
          (0x257b0e0fc87581066255820488acb673b600898d6b230640ccd5ed8627efd5e * 2 ^ 256 +
            0x46d4788b3d70ec4edef45a375336fb68b86455ae2aff0d44ed59654c5e97973d)),
        ((2 ^ 255 * 2 ^ 64),
          ((0xeaf5cddb726ace15159a8643779d6a0048bdeea9168ea312ddff3bad0ae7d81 * 2 ^ 256 +
             0xbe3439f171abb2b0d8c431fe0d80b54370f810dfe672107581e720e4658aca14),
           (0x3fc12583591b635717859758641273b2a1e22c70cfd00578c1e44a02e6f0ef7 * 2 ^ 256 +
             0x4a2c7997db6d76f3796343b6ef5ba72e30fe0a37a93a649ed737058df0f5ebb3),
           (0x91518e59de64f7f35bf43eb5173bb398e93b238cc883150e4289a67df4b575e * 2 ^ 256 +
             0xd2135ef208f4f3239f7376aade6634c5f28a31a1727d759426b84711b914d338)),
          (0xe22b14caf7a50831165a6c041fca495a28f21421c80677d532db9219bdd1af0 * 2 ^ 256 +
            0xfdfd6ccb77cdc291b1d06b1f13768f69f9ec8281c4ea2389354ac0f661c2f30d)),
        ((2 ^ 255 * 2 ^ 32),
          ((0x2e7480657bea47c528a0da702eca984c7d4294c0858f3fe797b6645c2138193 * 2 ^ 256 +
             0xf15e83e21853534611fa1d2568936426b95e63746eddba88af88a700997e3bf2),
           (0x9bee2c9031aeaf95665b639116aef93820e4057f8810d574bbdc76edfed4ba7 * 2 ^ 256 +
             0x3d3d0eabab256942e057d3e6caa82a61c9071189764ef75502143751f1acc090),
           (0xe43e852ba373c9b96a619f4998981077d760fc8b8be4135981f1c6c85a39306 * 2 ^ 256 +
             0x8bcc512f1370d4da857a7d0348abf66f217f3911bec8bf152c6e9c1270f99dd9)),
          (0x2c8eebe3af2b7c18818ad2141052273a6b3504ef305ac3db091f7f25b1f2ea3 * 2 ^ 256 +
            0xcdb6d25e54a9eab27c982875f0a73928a68d0cd030da53463b73c1ba0c2a9e0f)),
        (2 ^ 255,
          ((0x7688bc9c6f6dd856d53fd4e24aae09a6f43185dd7f7f821729b8fa5fe23fbd * 2 ^ 256 +
             0xec89a9c9510d7c8eb200900ee0295fbff713f41c38c0c992c155a54e546dddc1),
           (0x9d098c954d64695ad6a7b2711e85bd21f23cd21c1dd888eccace0f9dec14498 * 2 ^ 256 +
             0x225acc9590f75e9694e7c7dd9ff89f5f4886990f6928d353508afa3bfe4a3edd),
           (0xfc34a6dfa96ba47b03da521b261f9d1debae786dcabefc00e7fcec4ed52e9ae * 2 ^ 256 +
             0x15857376fa68b116af1178e3e2b894158ec91ed1188ff841cf54a4f66920bcec)),
          (0xdfa07301bf1fcb3c55042ad0d2d5060b51f631a43eb772a87f4a0250c3efeb0 * 2 ^ 256 +
            0x18b73e520465385974595b3bcf897b7e64931d931ea7270fdfc81c014a33b643)),
        (2 ^ 223,
          ((0x2522b6edd937b1ed1a009f2e6383edceed274382882ec4e906d2fde8929ccaf * 2 ^ 256 +
             0x99ec14730ec4a0bd17d07e0eb1d340ef381ddee99ab8c367ec6e6f0111b09a0),
           (0x605a34feddf93aed2a6c318d593377dee005bf9871add3aa540f12ccc0af70a * 2 ^ 256 +
             0xb36087e862d2b1c9889ab40b7fbd9a03c91d8c02fc77725658beae490a79006c),
           (0xcedc8f0de0fea63211055f6f12e7c64d0a2691d901ff6856968fdaa47a4f393 * 2 ^ 256 +
             0xe96bb7d5d2889b01a6f1167f7098ad4fbfd67d01b6ebff6bdeac0186d98e963b)),
          (0x8c72ca21d312b9004afd8af1f0814e733bdd6a59964c78d5fe3a79fb060f5b3 * 2 ^ 256 +
            0xf361051860298cd132e878d3e052b11482ff0bd52626b9ee93f003412ab1f85c)),
        (2 ^ 191,
          ((0x22e9f0a5cda152d6e72be036a2e4244c8e5015b4aa4277ee05329d0ee3a171c * 2 ^ 256 +
             0xdcfcc30e9b4d1c49b1d5fd5ae4ee5eab72c0a1409529126625571b0e56bb2e7f),
           (0x13064e7294cba0d5239458f4d94d3ec459097664db4ba10a6a1641de923b13d * 2 ^ 256 +
             0x2894493161628f65f98310bbe38a696d394f7bd4eb0042900cbef32f946e2b00),
           (0x220fd4d5f2c1ebc4152830c2821b4b8457e378bb841b3a4402b9534d6fbaa89 * 2 ^ 256 +
             0x9c04b7415e6266841490a771d82536d9c599d9e81ac46e238301fb109c350c26)),
          (0x1f024aab8727f564e4a3ac6310bef69196c653d5b2eabba55a005a057a537d9 * 2 ^ 256 +
            0x9c5c6decfdde018ca66a650e870dac3980c76767e15568ae25ed5c52cb5e538b)),
        (2 ^ 159,
          ((0xcea1cd6a43768bdafd844fce42a6c47e044e1b0d318d7467991f6d90ec22390 * 2 ^ 256 +
             0x7ec1f87dbeab5ee483850ac1a17416f504eb0364d93d35260dda6b4fcc326dda),
           (0xa7073c32071609f5254b181a76fc80af7f27625d04f5131c7ca3921c4b412b9 * 2 ^ 256 +
             0x3e45848bd4557cae8d07aadddfea5c289b573c6b47eaa8c947ca5fc0e1451ada),
           (0x9bcafb8ba7782cfe51e1ee9ec787bc6ffcb36965ff7ba7b1548941caee65cf3 * 2 ^ 256 +
             0x7e461b21f8fc139ba6a1bd4d8cd59e36f355341981e9c2cbc4808e23cc74d0a9)),
          (0x4fd270339de432c656321f49376cf4146ce8f6eb298f4745d6ba027fbdc647a * 2 ^ 256 +
            0x20fb961c44bab77f37f147fd3650d611ccabc96af20594031b9c4daec3d83bac)),
        (2 ^ 127,
          ((0x84ab31476181c8715241fb9dd21f28ed30dab55ffaf4ee79316bf4fed8ab024 * 2 ^ 256 +
             0xda199b7a509621d66dcb27695557474fa5d1d2dea0d3f64cb9e9a6438dbf40e),
           (0xd1b93db5df6a05fc9860bc223baf09f439c3c0e1cb3610b18b01410c8d8b80e * 2 ^ 256 +
             0x52a8c711df188d607c9413056be0702ca17a3d8f65785e736da2e6ee309c7218),
           (0xb5dfe7adeda13a727256b559e81f998f485d0254c006f2f9b51a7394b00a139 * 2 ^ 256 +
             0xf478fbf6e4fbf4b0cd28848293ddeaff3dc55e0610590d0d35ab8e156dbd3f11)),
          (0xc687b616d7e608ee66c59e54e8aa7c5cdf9c0f8b1d76f62053bd61282055c7d * 2 ^ 256 +
            0x2d6ecfe1bd95f295ba472b3d2ec1872055078634eec963bc11775226123e9bad)),
        (2 ^ 95,
          ((0x37c71f3b40f5a200d6fcaf5fa9031e2bdda72e9dca6e8d48f370e8a69ac531a * 2 ^ 256 +
             0xc2e15404e55804cceedd1efa01af82d3c862c2928c748d997a44d406528da13e),
           (0xc8e692b41daf91e036efe082989981112b47e1b2bcc6134526522f30f522c41 * 2 ^ 256 +
             0xdaf750c8d3665301ce65b5a957e5ef76b20599b737acaafe0d163eadb8adfd8a),
           (0xc47ca99f0188871a0554f73912d24f6901010b014b5439665e8ba996840c874 * 2 ^ 256 +
             0x6ab18dec4fca61aa4b91157ee592b30da3e18649e724672da999f27982804aa)),
          (0xcfe34e626d62be41b63523bca5e12adc1cb3a09181009e48f8328038e336faa * 2 ^ 256 +
            0x44bfbb41cacd70b730edc6057bd1b0991e515e9acb46c60a3b98a93dfa08778d)),
        (2 ^ 63,
          ((0x841a9602937c6ec0994e5fe9b80fc158dc61ad1503d05c0c0b5dc7f145b9e48 * 2 ^ 256 +
             0x2ce51482411f0d8378f22a405152451f73bd1e565ebc2469543a71532906dcf1),
           (0xf2cb7ac141f90cae8915c2987b33e1aff9837d3059b6262008d65512b3f836e * 2 ^ 256 +
             0xe9d8cbd8b50700aa1dc006484df2eacf2c48a710747554c2220615dc25472405),
           (0xa905ece39f00630d4688c9a92d347cb0dfee9dc7859989865d9c44a1c884edd * 2 ^ 256 +
             0x8bde188aaca8f8bdcd13720af51dbc6a7581a95d584849090d21fb709427b52d)),
          (0x460189f8c5ed4048259066f53e0a429caa98bf7d778bb7504c726fab13273 * 2 ^ 256 +
            0xcf39f69d3cacdf284366002a5f27f98a7af4ec11c5009f69f5d995cd342c91b4)),
        (2 ^ 31,
          ((0xba5e1b83347f12f2649a143a4daa5a82bc932803685213d83d49c70c1fb9d96 * 2 ^ 256 +
             0x52376b6fff9a84ca957403c2947f0a55ef3f5139fc350ee5d083337e062b61d6),
           (0x7abbe83f95f7bedb970cf2fc47922766abc019bcb9fc03912ffc3bd78218e73 * 2 ^ 256 +
             0x4f7dccd2f1b2827fb566591b491229cb45ac24a4415854e6d11ef30ec3fcfa4d),
           (0x65d9fe44006849eb971bfa256df5b052dc3da3db455ed181e2e1f4e9664e000 * 2 ^ 256 +
             0xf15a4237b95eb37d27f08f7243e4fcf966f7582872b3b9efe6800b0b10e82a6e)),
          (0xbb28cfe77a7897b080a9ebf35eafda606f55522957a131d3679846a9e1746f0 * 2 ^ 256 +
            0x57dd60ed949a806b6eb57bae08d21a6f3506ac79d242d5da1534b15670a306a1))
      ] := by
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact jacSafeLen_certifies_prime
    (b := (0x58d0fac687d6343eb1a1f58d0fac687d6343eb1a1f58d0fac687d6343eb1a1f * 2 ^ 256 +
        0x610ae5878e4fd2872a919580d5a5883da9699e752a261ab56d97c8d84a15afae))
    (s := 0x4000000000000000000000000000000000000000000000000000000000000001)
    (t := 340282366920938463463374607431768211457) (len := 14) _ rfl (by norm_num) (by norm_num)
    (by norm_num) (by decide) m511N_step_1_prime (by norm_num) (by norm_num) (by norm_num)
    (by rw [← pow_add]; congr 1)
    (by rw [show (14 + 1) * 2 ^ 5 = 255 + 225 from rfl, pow_add]; norm_num)
    (by norm_num) hcert

end Papers.arxiv_2408_02826
