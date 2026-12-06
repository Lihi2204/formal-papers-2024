module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hilgart, Volker Ziegler, "On the
   unique solvability of the simultaneous Pell equations $x^2-ay^2 = 1$ and $z^2-bx^2 = 1$",
   arXiv:2406.06191 (v1), https://arxiv.org/abs/2406.06191v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2406_06191.CertDefs

/-!
# Algorithm 1 Kernel-Checked Certificate Part 15 (`2946 ≤ b ≤ 3201`)

Kernel-verified (`by decide`, zero `native_decide`) Algorithm 1 range-search certificates for
`2946 ≤ b ≤ 3201`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06191

private def certChunk_046 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 2946 (packHex 0 [
                0x100cd0,
                0xe8b171f0ab43e4000d8001ec82810002138768eb3d77c4ba]))
              (.leaf 2947 (packHex 0 [
                0x124311,
                0x9a5af98e152863e01200031903010005d00f24011e2a451e])))
            (.node
              (.leaf 2948 (packHex 0 [
                0x200000,
                0x21ced47a7d6ea01b15b6e270ac0aa4051e007020,
                0x55cd03b6d574556180000d21820004f82beb1d2db89652]))
              (.leaf 2949 0x1000678d15e318c6f4764)))
          (.node
            (.node
              (.leaf 2950 (packHex 0 [
                0x80000000000000594c5f6be2,
                0x558b7e2fc7018550538027926381000aa968ee915548d21e]))
              (.leaf 2951 (packHex 0 [
                0x147c7c,
                0xe4d19ac201bb40c01300035c83010004d9c7375d7ca78c92])))
            (.node
              (.leaf 2952 (packHex 0 [
                0x1000000000000db434eacf09f02875ef0fbfbe34849,
                0xc8511ed101c0000000000006824b6b91a3d03f2190f9f8c2,
                0xe02e601792c1c3000000000000000874445b50e105f2001d,
                0x1980e90036cd182815defa81de773b2949000490007f6142,
                0x3c9d8bffe17f7169f00009408100021427613170fef02,
                0x10208000c511af188f4e7922c088000d7157fd587737bce2]))
              (.leaf 2953 0x217f3231337df18ec))))
        (.node
          (.node
            (.node
              (.leaf 2954 (packHex 0 [
                0x100722,
                0xac6048fad66328e0088000e1e28100076286328f8c1136ca]))
              (.leaf 2955 (packHex 0 [
                0x300000000000019e3d059c69bc3e45c26,
                0x1ddd0e60fd809eb44804019012365e6e12dc661800f40017,
                0xb05020008b4f267233ae0e9041030002ca989b5aeac0ebe0])))
            (.node
              (.leaf 2956 0xb95d4b8423a904360)
              (.leaf 2957 0x4000271845f5f240aa96a)))
          (.node
            (.node
              (.leaf 2958 (packHex 0 [
                0x140000000000,
                0x8f5bc227e7896316d2a2dc2545c07a40769d92020000000,
                0x7ad47d788c586d382e8a7813e005c44181805dd0,
                0x5ee25842f76fc800023e080c0039a24ccd5a3f07ba180000,
                0xdc306000dd047491f9ea9c9ac085000436ecf2732ba1e714]))
              (.leaf 2959 (packHex 0 [
                0x800000000000333ece49ef96,
                0x6fccdaca862289d0c480a4db24010027549c57524dd63880])))
            (.node
              (.leaf 2960 (packHex 0 [
                0x80000000000000,
                0x2b948f22805df6423f212ee134123007e148e0c0ca3174bc,
                0x4be595b87300288004c40a08002350118404e1b233500001,
                0x703040014c2b71dc0472a8fd408400054b876d2728f40156]))
              (.leaf 2961 (packHex 0 [
                0x3000000000002dc3dfdd699ba507c7432,
                0x1aa519a23a02646b4804183170fb98538d892c9401a4003a,
                0x445020005e98187e97c5debec1030013d730ace4ac25600e]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 2962 (packHex 0 [
                0x30000000000088bc1be917c97697e423f,
                0xb7f71d42acc33f38090469c0ce80d7f5947e26d801dc0047,
                0x705020002f52b31a8aa2c787c103000516bbba950eccf19c]))
              (.leaf 2963 (packHex 0 [
                0x80000000000009ba4e06af8b,
                0xc589563fe8b488709ea073554401000aed274c8d5d294588])))
            (.node
              (.leaf 2964 (packHex 0 [
                0x5639ecc5526d17bf2fd040294007b,
                0xb860200d50f0cedd97daae56c102000c186e71af6b0ae56e]))
              (.leaf 2965 0x30017036947722a196cf0)))
          (.node
            (.node
              (.leaf 2966 (packHex 0 [
                0x102bd6,
                0x92f8e18bf77efee00b00015ca2810008237df9205b825c42]))
              (.leaf 2967 (packHex 0 [
                0x80000000000001,
                0x27124d81e05ba6ddac78b3e1a01b880fb650e0ccb26dbb40,
                0xfb4b42a15980378007ff8a0800b8539ecc3402b187d80002,
                0x8304000bd35711c4667ebaf408400047d1d54df6f715ec4])))
            (.node
              (.leaf 2968 (packHex 0 [
                0x200000,
                0x6bb38893c3b877873dbe9fb0ae0ad0053f307020,
                0x11bd0bb622baba1e1c0000d418200024df5cbfe07eadcca]))
              (.leaf 2969 0x27ae3c2ee1b88879fa))))
        (.node
          (.node
            (.node
              (.leaf 2970 (packHex 0 [
                0x12000000000113008bf8e01156c,
                0x52feeba696647871b0a6c63922000000000000116817f2b4,
                0xb817dc5e1d64afc4204d70376bd2038000000000000051ab,
                0x68973158d95036bcda83d034c0126ac38641b0f5bba06649,
                0x72551a011e0030f630500fc43f8614a224b3b0a000411102,
                0x144e163adebd21e4f000056861400ca2ec250e0588417,
                0x6820a004e404649250b6eb75c08900067cd710208bfc99ea]))
              (.leaf 2971 (packHex 0 [
                0x10000000000000001827d0,
                0xc32be65f1c9de101b60062d83010021112e5a8d87fca1ca])))
            (.node
              (.leaf 2972 (packHex 0 [
                0x201285,
                0x5ef26d93c03bea60082000d10283000529f0845e9df7f632]))
              (.leaf 2973 0x200039871dfca02ece114)))
          (.node
            (.node
              (.leaf 2974 0x29d5b200a2ac95944)
              (.leaf 2975 (packHex 0 [
                0x8000000000003f,
                0x45ab1909d7d81a2519a7d322502d2823cca100c67e469ee5,
                0x731f445ba70050800ed48c0800115799f510bec2d7880003,
                0x10304003a84b42ab08275e5cc0840003645a07f8a7ac00e2])))
            (.node
              (.leaf 2976 (packHex 0 [
                0x400000,
                0x22b8f2a3807a46eb8f7f8f308807b002fa287040,
                0x34eb1116e61f7a59b00000a01850004de4f6e9ff0d7c874]))
              (.leaf 2977 0x1002da12da128c8c7d0dc))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 2978 (packHex 0 [
                0x60000000000000045bcf8e6d6f4df,
                0x6aa7ad320f80d5804b238e08013e6176034cad8d5a600009,
                0xc4040011505a4b63f8e2d2bc083000296f800161b51e6f0]))
              (.leaf 2979 (packHex 0 [
                0x100000000000000087c0fc,
                0xd0646eec8a363f5027800b68e301000293b760dd3daba508])))
            (.node
              (.leaf 2980 (packHex 0 [
                0x4e19c2345aedcdb8b5d84033800b2,
                0x98602000bfc1b41591e9e00341020008f6f076854e21be32]))
              (.leaf 2981 (packHex 0 [
                0xd4162e89c6b128f91d28c02f00099,
                0x7860800132124563038ceff2c1080005833ee05960f3b5d8]))))
          (.node
            (.node
              (.leaf 2982 (packHex 0 [
                0x500000000001ba79e3,
                0x72f0032f749d45eb14320a31d442f6e09080000000000000,
                0x1fb184699111fbee5d9dace1080eb80587e8e0c05206f3a1,
                0xf7faba94b980228003a78a080023a9d9ce4dbc8f8a580001,
                0x34304000e255100fa3b2b9d7408500067adfe8dd52867d54]))
              (.leaf 2983 (packHex 0 [
                0x80000000000000325211faff,
                0xc9d98226ad4085204f40244f43810009f0a0bb83f194ce66])))
            (.node
              (.leaf 2984 (packHex 0 [
                0x2281da,
                0x8c97160b49fe39401260033223020002382e08f9e3b5eb36]))
              (.leaf 2985 (packHex 0 [
                0x20,
                0x2cdcd2dc0a6a688e400048220100045e808848c988668a])))))
        (.node
          (.node
            (.node
              (.leaf 2986 (packHex 0 [
                0x40,
                0x6b04021b13240881040004002030002216cd8e61d5e94a2]))
              (.leaf 2987 (packHex 0 [
                0x6000000000000003e8e6c9fb758ac,
                0x503ea3e20f00cf8047ab8e08002d634c876dc45239b80008,
                0xc440400032bdab99adee9e29c083000df45b5b6c53462dfe])))
            (.node
              (.leaf 2988 (packHex 0 [
                0x100000000000001,
                0x2d34ca12eb9dc1191b9ccbe17c18880cf560e183277e11bf,
                0x69d8a38f7f80330006eb8a14056ecabe8bdb7126dda80001,
                0xd830a0011a3dee2d111ed28ec08900020411174a17767a0e]))
              (.leaf 2989 0x1000d5030371f2863f8ca)))
          (.node
            (.node
              (.leaf 2990 (packHex 0 [
                0x300000000000069ba2f5d77a1cbfdf062,
                0xcbc713e1904153dfc804043fc54eac9b2811a080014c0027,
                0x54502000c1af04a59ca24e27c1030002516076ae874d74ca]))
              (.leaf 2991 (packHex 0 [
                0x80000000000002c5ee9a0c66,
                0x8e777dbb427386c0742044a6e40100021bef582a66be68d2])))
            (.node
              (.leaf 2992 (packHex 0 [
                0x4c7e5e1e984a298d8360c02500067,
                0xbc602001f06d7f4d8de1acd60102000600d2573bae91e518]))
              (.leaf 2993 (packHex 0 [
                0x60000000000091a879,
                0x37aa076266e346602c91e02c7c376f7c90a0000000000000,
                0x593f5ffb5b294992626a1821381268080940e10a4c7c5922,
                0x86907404d2003d0009518a0c023347f4c0edf4cd02980005,
                0x644060039e5ca7a886162dea410600041f6f78cf0ded7fe8]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 2994 (packHex 0 [
                0x10000000000000003f44f2,
                0xd909c117798bea5028400bc7a3010006e681daa2fd84c1b6]))
              (.leaf 2995 (packHex 0 [
                0x110e64,
                0xffb840fbdfcdfca015a00431230100024900ba2c84b257aa])))
            (.node
              (.leaf 2996 (packHex 0 [
                0x100fb2,
                0xf29f536d16aac1a0082000d5028100034641b132c3ae3f00]))
              (.leaf 2997 (packHex 0 [
                0x300000000000019b63c5146c032e4fb0a,
                0xf3791561b98190258804064f29d822ec77949f2c0160002b,
                0xd850200007300fe56dac14ce81030009ec6ade606a387aba]))))
          (.node
            (.node
              (.leaf 2998 0x638e48a76dd49e04a)
              (.leaf 2999 (packHex 0 [
                0x80000000000001e45cdaabc3,
                0x3e6b33f7723f86606ba03c78e3810cd89e5d707b2fa4363e])))
            (.node
              (.leaf 3000 (packHex 0 [
                0x300000000000f1e3356d54d8b15a9c58c,
                0xbe951a6251c28fc949041e3777c9eecdc07e31e401b0003c,
                0xf450200096cdbc52501be69ec1030011edff444b7b70885e]))
              (.leaf 3001 0x155ec04a099049e3e2))))
        (.node
          (.node
            (.node
              (.leaf 3002 (packHex 0 [
                0x60000000000000202a0b07fd058ef,
                0x3f83785614c14380963a8e0800771be3ca3b3837b668000e,
                0x604040029f1602087917567580830002d990ee99a8ce3e42]))
              (.leaf 3003 (packHex 0 [
                0xe00000000000157ab0376b0d4d01707fa39a62682fe0277,
                0xd11018000000000000029f11d471bd209130b70ee41f01b2,
                0x9a6a1c287e028d01331c2e135b9007b0012de1420055db,
                0x5a2020fdb52e440001270810002ff7488b6e9584f4c80001,
                0x20308000ef38e2f0b69a664200870005d89e72bfa40836a2])))
            (.node
              (.leaf 3004 0x4f815b757c459315e)
              (.leaf 3005 (packHex 0 [
                0x600000,
                0x66699a185f27a1ea2c440b088079c02ebc87080,
                0x7c27b1e36c8fba086400009e18700538d785995df0867da]))))
          (.node
            (.node
              (.leaf 3006 (packHex 0 [
                0x12a33f,
                0xe12e2372bb46d3c01280033c430100030299ce6f16aac390]))
              (.leaf 3007 (packHex 0 [
                0x20,
                0x3332ff09a662d632c00046e20100025d4b9df11917ce1a])))
            (.node
              (.leaf 3008 (packHex 0 [
                0x140000000000,
                0x18df598acb614034570193968c5f88140821c22020000000,
                0x81e93ba4b3e72b1dd2a56814d00634c1818038f7,
                0x2a538704a546f900025e08080003e8f56b7faea0f3080000,
                0xe4306000b076aac7229bc2d08085001034e6fe58a92c285a]))
              (.leaf 3009 (packHex 0 [
                0x10095a,
                0xb005ebee46536a60086000de428100024712b664f984c620])))))))

/-- Kernel-checked Algorithm 1 certificate for `2946 ≤ b ≤ 3009`. -/
theorem certChunk_046_ok : ∃ node : CertNode, verifyNode node 2946 3009 = true :=
  ⟨certChunk_046, by decide⟩

private def certChunk_047 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 3010 (packHex 0 [
                0x4000000000000000bd0048c2c31a162d0b97e049c0146,
                0x10602001e539c78f5a0d3d6b810200026f3eba4445e327b4]))
              (.leaf 3011 0x1798510c7cfd1b8576))
            (.node
              (.leaf 3012 (packHex 0 [
                0x20,
                0x1134a134d38af4bf4900008c0201000d5bf71561cfcfeed8]))
              (.leaf 3013 0x20002ab221c4299cd9d0a)))
          (.node
            (.node
              (.leaf 3014 (packHex 0 [
                0x700000000001850e274,
                0x8d69b7c1608ea4c5a926a3f5863de7890c00000000000035,
                0x20b405a1f95e32e04fe9661c41f38135c610140000000000,
                0x141e4c0f7bcc930376322407b001e068c100209807c5,
                0x3b1119a391801e0002e90a0c0078b8eb1e60ba7cb7f00002,
                0x4030800071da8326708713214107004f500b488ff54cd7cc]))
              (.leaf 3015 (packHex 0 [
                0xc00000000000042,
                0x8eaf4e332ee271da03a51a1ec2300176ee90140000000000,
                0x1652506a3c002f2a1560dc0878023340c10047cf0b19,
                0x31990e6ab4802080034e0a0c004e5589ce9ae52ba1780002,
                0x78306001c55c4d210ffaa78641060002811a94ea79da38d6])))
            (.node
              (.leaf 3016 (packHex 0 [
                0x400000,
                0x127a1a1ed40e59a79dd9a8690f211240b51a88040,
                0x34e911a74db16a670c00013818400027dedc02f6393809c]))
              (.leaf 3017 (packHex 0 [
                0x80000000000005aaaf5efa54,
                0x1534c7ef962c8780878058ace40100033962b1b8322bb4da])))))
        (.node
          (.node
            (.node
              (.leaf 3018 (packHex 0 [
                0x100bd4,
                0x6ddf0bd4da037620092000fd62810002e0de28c0b64e22d8]))
              (.leaf 3019 0x156a3c154e6a64d354))
            (.node
              (.leaf 3020 (packHex 0 [
                0x600000000000928176,
                0x7d135c001da2cfd396f1c028442eee6090a0000000000000,
                0x225fda5b936e331c158f1a212410f006fe38e105842c5acb,
                0x5c8c259be380390008560a0c01e34c60626db9fefd680004,
                0xf440600169bbb5e267dcb59c4106000758db91c81b5a1862]))
              (.leaf 3021 (packHex 0 [
                0x1800000000005f27e9b637426af43ec,
                0x645d94e43c694092b349224000000000000003413ad285d1,
                0xeba829cb434098002ab08c1c01759e19aa3e32fe09800006,
                0x3440e008d2ad97902068d41d808c0003be15f984352f0cf8]))))
          (.node
            (.node
              (.leaf 3022 0x10c061e8fa183368d6)
              (.leaf 3023 (packHex 0 [
                0x140000,
                0x11bfbff7db495206bfbdaaf7446854c0407332020,
                0x22542d34938693f6acae380ed003899181,
                0x800beb57b91412274bd500018d880c0007c1fc00f0d37df6,
                0x8206000730a09af6d5ceb6e8085003cf5a5bacebfd61f6e])))
            (.node
              (.leaf 3024 (packHex 0 [
                0x140000000000,
                0x14105c5c1b2b761380256c81063a054d06654a1224000000,
                0x876cc30abb44d00b18bc81843b042402ab71204000,
                0x10a72c67bb4c18434d991a783c033c011d4838,
                0x7a24c62fe4e890d058ca00142003b8a306012a3f504d97e7,
                0x217e4a007e000c6c2850031e1f18b5e6d29b04c00014b102,
                0x800ffb5fb964687bed5b000022861400811142ed54469a07,
                0xf820a000e587902dc178f374c08a00073ffbfbe244255728]))
              (.leaf 3025 0)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 3026 (packHex 0 [
                0xa00000000001e008d9,
                0x6747e7be329ff4f7a6f1d02a683330189100000000000000,
                0x6f17ba3ee1e6ef66da023a0f00cf0047580e180386283d6,
                0xcd2a749049801f80031b8a14003b794450ca05c846980001,
                0x1430a000275f4fd241754c25c08a000d7354c5a9675e9fee]))
              (.leaf 3027 (packHex 0 [
                0xa000000000000838600bbaa70abc6b,
                0x9ae10b62342a682040e10100000000000000010691d1ace2,
                0xa15d6fab2dc076801c510c0c003f2844902a45243028000c,
                0x6c40600243f9a4e79050a44c41050003786eed8011e39bba])))
            (.node
              (.leaf 3028 (packHex 0 [
                0x2034f5,
                0xd0fe0731a8eb7ec00a800141a2830026306625f658fc3528]))
              (.leaf 3029 (packHex 0 [
                0xc00000,
                0x70f0afe5a4a5908ef25c23610b21e34b449831090c0,
                0x5671480d09f7ff25d400031a20c0002aa86434bb1fa39ba]))))
          (.node
            (.node
              (.leaf 3030 (packHex 0 [
                0x600000000000ae1f84,
                0xd3f63bc5fc78e53149f1c028542f0f8490a0000000000000,
                0xb02c6263b147d7e9a8d71e12410f8070230e10660371ab1,
                0x2653fefeb900390008598a0c00434542c3b5055ab9580004,
                0xf8406007846238cc141112e24106000248daddff00313280]))
              (.leaf 3031 (packHex 0 [
                0x8000000000000bae1878941e,
                0xdebd149ebc5a8890a2e07884c401001d77cc1e77f835d39a])))
            (.node
              (.leaf 3032 (packHex 0 [
                0x200000,
                0x299483636c0423fb16e734b0c60cec07129c7020,
                0x129b2b9a89c925fd900000f61820004fff8f6742f0fa032]))
              (.leaf 3033 (packHex 0 [
                0x80000000000007333e36eda0,
                0x27c66a0e416e8800942066ef24010002d82857bc3a7c90bc])))))
        (.node
          (.node
            (.node
              (.leaf 3034 (packHex 0 [
                0x200000,
                0x2e13f0a7073aefb13a6031b5317e20382061ac8020,
                0x197eee9a5c5098a678000210182000326ddf62968ddf652]))
              (.leaf 3035 (packHex 0 [
                0xc00000000000054,
                0xa775d94c96089f2ae6ac8a1ec23201790090140000000000,
                0x8d7bff4888753e090608c08780235c0c1000277caa8,
                0xabe04708a380208003510a0c00c257fa5632c2dd00500002,
                0x7c306000d26f2c350c4a0ac701060002c09c572823bb3d64])))
            (.node
              (.leaf 3036 (packHex 0 [
                0xc0000000000002f,
                0xae7980031408ae22b1d3161c81f58137a890140000000000,
                0x4538a8c525b3db41723edc07b801e2c0c10028a4cdd8,
                0x558db6dbfb001e0002eb8a1000389b9e6dd44ca183580002,
                0x40308003678dc073833ddd8941060003fab37efd4d0efd3e]))
              (.leaf 3037 0x20002180efa90b862fe54)))
          (.node
            (.node
              (.leaf 3038 (packHex 0 [
                0x5000000000008c8987,
                0xf109ee4d281312abdb3234379c5066b49080000000000000,
                0x25265c6982ada11f78d2a2211810100665f0e0c0c45a730c,
                0xb9f70b12d780250004128a08008832b725e47ba399b80001,
                0x483040056565c08ffbc602d740850002f30c2bc463b34822]))
              (.leaf 3039 0x67fc25f2389005e54))
            (.node
              (.leaf 3040 (packHex 0 [
                0x400000,
                0x5510c2f324c1eb6952fc6188b19e2428273c5c8040,
                0x1ba207969a8a99d250000244204000b35f7b54eb3a3770e]))
              (.leaf 3041 0x2e713fa25c2a9d766))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 3042 (packHex 0 [
                0x20,
                0x2b8b32dc8f87ee36bc0003d4201000250f3cd3f734ea056]))
              (.leaf 3043 (packHex 0 [
                0x60000000000001046bfce9ab03800,
                0x8f982f618819780dc818e080137f8b4ca7150cb69600012,
                0x8c404000a60faf299d795d114103000204b5696a2f6dfeea])))
            (.node
              (.leaf 3044 (packHex 0 [
                0x60000000000010c4f3d32396f8f2c7c08,
                0xdab13a188014859480808300b8417a88a30108c01480026,
                0x64506000fa08b0ed8cd3cf988106001c2e58d278001fe75e]))
              (.leaf 3045 (packHex 0 [
                0x600000,
                0x88f8ed6ed8e80037ef299d08807a802f4147080,
                0x6277746debf7fdc8d400009e1870038d5b6cf6bd7d8a54c]))))
          (.node
            (.node
              (.leaf 3046 0x13d915b44219948200)
              (.leaf 3047 (packHex 0 [
                0xe000000000000afae101dd975b8bf9683c39626c3050281,
                0x131018000000000000010f7376c66c793e7742273c1f81b5,
                0x9c4c1c28cdf924836ed787e6a89007b00130d142002851,
                0xb247943a64dc7300012908100031b2e932783b818c880001,
                0x203080012212090754d6ea424087000b421da03e2e5f7dce])))
            (.node
              (.leaf 3048 (packHex 0 [
                0x5000000000011d0a6a,
                0x8c4384727bdc432c9ff1e02c7837641c9080000000000000,
                0x353def6b636a21f2a5cf9e0f80d7004bf98e0c02e817306,
                0x4834a824be00200003418a08008a871af838c9b93a980001,
                0x1c3040015a049e34cfcf7d358085002e3ea79f7ad5d2e052]))
              (.leaf 3049 0x3496beb9f5cb9ae12))))
        (.node
          (.node
            (.node
              (.leaf 3050 (packHex 0 [
                0x400000,
                0x61cafb930c8302a3a2b27107005dc01e48c7040,
                0x14684e0b83fd0bccfc00007e1850002217d395eda22f1e6]))
              (.leaf 3051 (packHex 0 [
                0x10000000000000007fbbde,
                0x9f37dbfbea53bdb029e00c8f8301002f349665f741fd0cd0])))
            (.node
              (.leaf 3052 (packHex 0 [
                0x200000,
                0xa9695f96df230a465ad71830e810200a371c8020,
                0xba46d4be8994f880c0001281820004409b75bbc06be8ec]))
              (.leaf 3053 (packHex 0 [
                0x60,
                0x66b540184e25e23eac0003902050002991a50dacbb0f212]))))
          (.node
            (.node
              (.leaf 3054 (packHex 0 [
                0x600000000000001df23675d8a7059,
                0xabd2d17e17017280bc708e0800ee88ad0694be7fc1d80010,
                0xb4404000d1d404404cb167ee410300036d5fc78dba8f2086]))
              (.leaf 3055 (packHex 0 [
                0x30000000000004491fc75ccbb3c76695a,
                0x458b11c15501045fc80402a6a33128f978ed35e401280020,
                0xe4502001c0cee67d1f957414410300023f24ef145c4c4c02])))
            (.node
              (.leaf 3056 (packHex 0 [
                0x100000000000000020db81,
                0x6cea9ca589aff450164004664301002fdcd971362409ec2a]))
              (.leaf 3057 (packHex 0 [
                0x1000000000000000580f3e,
                0x11a54f126f57687027e00b96a301001078a24bffbb4d5a52]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 3058 (packHex 0 [
                0x139319,
                0x64cc67eaf5290aa0174004bbc3010006ada3db85843c4996]))
              (.leaf 3059 (packHex 0 [
                0x4a5357d4ae952bf05572402800075,
                0x8c6020003000a26e3d94140a41020008d7382fe526be12fa])))
            (.node
              (.leaf 3060 (packHex 0 [
                0x600000000000001e7898e5d4ef126,
                0x2374704614813e80927c0e080167b6cd14aa86dd0d60000e,
                0x1c404001b39284e928362490808300038a7169208c4dffde]))
              (.leaf 3061 0x1000221a2f350663e48d0)))
          (.node
            (.node
              (.leaf 3062 (packHex 0 [
                0x80000000000017,
                0x99365243cfcbe9a035e19662402b7821981100ea08113e25,
                0xaa940d5f42804e000e1f8c0800e49fd5cdd1cd9b05980002,
                0xf83040033b42b1ca5babfeaa0084002c44998d56f404da94]))
              (.leaf 3063 (packHex 0 [
                0x101c36,
                0x4940a93adeed574009a00116628100040c3952d094be634c])))
            (.node
              (.leaf 3064 (packHex 0 [
                0x80000000000e9742c6bece4b,
                0x28b04c44130a8ec15ae1a8eec4810002c009be0b7aab9046]))
              (.leaf 3065 (packHex 0 [
                0x1000000000000002b6ff0927c,
                0xa4099040c94a841039801542a3820012c69c305ace54277e])))))
        (.node
          (.node
            (.node
              (.leaf 3066 (packHex 0 [
                0x300000000000075452888815add906276,
                0x885d1361828140c488040530b20913d60d0684d401440025,
                0xc85020001575475484c0d302810300125efcd7446f3f152c]))
              (.leaf 3067 0x79ddd6ff0c7cff254))
            (.node
              (.leaf 3068 (packHex 0 [
                0x400000,
                0x66a4892cc6253fca4d5d74fb134180013d3288040,
                0x8a2ab51e82adeb46000019c1840002f1ab91339194bdb8]))
              (.leaf 3069 (packHex 0 [
                0xc0000000000000006c785f34b4c37dcb05f0602fc009d,
                0x3c608001ac65c48aebce083cc10800162df6d997a4267d10]))))
          (.node
            (.node
              (.leaf 3070 0x470823f300bc1d9ea)
              (.leaf 3071 (packHex 0 [
                0xc00000000000042,
                0xf4a5a3ad45c9cce33e00aa21827381c51810140000000000,
                0x2c3741c7bd58dd780b490c0948029330c100559c436d,
                0x974c82be3e80230003bf0a0c0015f11949d75fffa8c80002,
                0xb8306003a788e4117159ff238106000575715d91c1ec5796])))
            (.node
              (.leaf 3072 (packHex 0 [
                0x400000,
                0x1cbfe38af2577a6ec46af9110e810000a18348040,
                0x1a05bca3d89a4d23b8000126184000fb245e1528b8dcdaa]))
              (.leaf 3073 0x3468ed4f2fb40567a))))))

/-- Kernel-checked Algorithm 1 certificate for `3010 ≤ b ≤ 3073`. -/
theorem certChunk_047_ok : ∃ node : CertNode, verifyNode node 3010 3073 = true :=
  ⟨certChunk_047, by decide⟩

private def certChunk_048 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 3074 (packHex 0 [
                0x200510,
                0xb4fce5a37373fca009a00119028300032176419a2d69b7f6]))
              (.leaf 3075 (packHex 0 [
                0x4e61d79fd66a58c13c26002900079,
                0xf4602000e14a035050a1a046c102000af7ccbc06f557f88a])))
            (.node
              (.leaf 3076 0x100024f53b1e006356116)
              (.leaf 3077 (packHex 0 [
                0x300000000000003f70f09676b,
                0x1444902b98f5863067c038ed03870004326ee7133f81d7e2]))))
          (.node
            (.node
              (.leaf 3078 (packHex 0 [
                0x600000000000001cc4921d18ec078,
                0x7a60b78211c1030067b30e080024018802903de711f0000b,
                0x34404000c847f5f4ffe4aeec4083000322c27cd5c870959e]))
              (.leaf 3079 0x48afae149bc75d3e4))
            (.node
              (.leaf 3080 (packHex 0 [
                0x1200000000008ac1a1cecb24c57,
                0x53047ed03a64907508af0f69220000000000005460cf9941,
                0xfc0b9f8b2bd552c4384f7039d2c203800000000000003a47,
                0xb4fb7c55d264cea2c783e035e0131963863e479f324ec2b7,
                0xd1f29601240032783050060e00a7a6ac9ef688200042a102,
                0x805d80bf43c4965b79af0000580614002ef3b06dfd0f24f7,
                0x9820a002029859b662f6039600890003a47718d5d2180e9a]))
              (.leaf 3081 (packHex 0 [
                0x5000000000006c46f3,
                0xf82d2d37ba57b587f242397c54f3389080000000000000,
                0x70888effe6583011cfa532120107806aee0e0c07e8e20b3,
                0x86457dde600258004348a08001a2c883537c9a668580001,
                0x5030400263f6f4503073088e80850003a6d3c45133279fe6])))))
        (.node
          (.node
            (.node
              (.leaf 3082 (packHex 0 [
                0x800000000000001e527328fa,
                0x46236836a1b384b045e01d78e381000293464a91c266eccc]))
              (.leaf 3083 (packHex 0 [
                0x8000000000000021044f4b25,
                0x38e613772a584603f8019218381000462cb61024b40f4c2])))
            (.node
              (.leaf 3084 (packHex 0 [
                0x1000000000000935188a44045,
                0x154b124e612a8af0e3c0d2c8c40200078bef3b7b2aada51a]))
              (.leaf 3085 0x300058e2639dbec294658)))
          (.node
            (.node
              (.leaf 3086 (packHex 0 [
                0x1000000000000000204969,
                0x1712de48de7164f01c60068cc301000283611375e5506a5c]))
              (.leaf 3087 (packHex 0 [
                0x200000,
                0x4ddb0dba9b34b9069601f908e082003447c7020,
                0x22ae634cfa8fac3500000a6182000357badc3123f049e6])))
            (.node
              (.leaf 3088 (packHex 0 [
                0x1033f5,
                0x4e15d4ea8bad1ee00ba0017b828100026a2aacf0be503dda]))
              (.leaf 3089 0x24a56d95f18d5c4da)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 3090 (packHex 0 [
                0x6000000000000002f886c8402cbf2,
                0xbd215b5e0e00bc003cef0e08001fc9e4773dd72012f00007,
                0xdc40400034ab23abeff3d294808300053b9cf83520372a72]))
              (.leaf 3091 0x3e10f9a60cddf1d5e))
            (.node
              (.leaf 3092 (packHex 0 [
                0x2028c6,
                0xad6fc419306158200a60013c62830b79d919927638631ec0]))
              (.leaf 3093 (packHex 0 [
                0x3000000000000000a2357d,
                0x79c36a5babda38d027000b24e304000671f52af04f30e38a]))))
          (.node
            (.node
              (.leaf 3094 (packHex 0 [
                0x1044fb,
                0x543bb11371788fe00b40016c22810003ffc44de70ed95ce6]))
              (.leaf 3095 (packHex 0 [
                0x105779,
                0x825b5164fc49aca00ce001c682810005131d17e470200efe])))
            (.node
              (.leaf 3096 (packHex 0 [
                0x80000000000000,
                0x184e072ec9288706184864614813e80926b0e0c04d7f9510,
                0xed19a3d103002b8005528a08001d94eb03644f27b8b80001,
                0x8c304000235c0021478b88f200840006b87eb6a026d4c010]))
              (.leaf 3097 0x4d357421a813ce04a))))
        (.node
          (.node
            (.node
              (.leaf 3098 0x10005b2d1bf130bd6209c)
              (.leaf 3099 (packHex 0 [
                0x8000000000000b,
                0x423f356eed3f6def705ff62442bd022116900d9345d8c5f,
                0xe231ba9a4f804e800e440c0800339ee575665a3e45000002,
                0xfc304000a3118eeb832cf087c084000749c47ddc6f1a4ce8])))
            (.node
              (.leaf 3100 (packHex 0 [
                0x3000000000009228737bf39570d296169,
                0xf4df22034d849dbe8904825826e3c933d7f4a0ac0220005a,
                0x185020008415669953f2dc0401030078c1e51a605bfcee9a]))
              (.leaf 3101 (packHex 0 [
                0x18000000000000de7e9c6d009,
                0x3b1baebafded88c0a8207f23440300034d180dd991f05f70]))))
          (.node
            (.node
              (.leaf 3102 (packHex 0 [
                0x300000000000022a22c92610445176094,
                0x1f031241644117bf480408ea603a30efda53306401300022,
                0x78502002d17cb10075448aa841030005c203582162622f20]))
              (.leaf 3103 0x161e650f88b0b07bc6))
            (.node
              (.leaf 3104 (packHex 0 [
                0x100000000000f92ca2ae895bdd844eb,
                0xca211fe40461c881bec1218000000000000001b0d595d4b2,
                0x328db11361c08f8026e38c100003ef8de0931d7625a80005,
                0xd4408001ab287d29ec701ebec088000c837b6b65bb9a9246]))
              (.leaf 3105 (packHex 0 [
                0x100ace,
                0x8b8373f5a69dcae0086000dd428100073a92a1ded9d8c9f6])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 3106 (packHex 0 [
                0x20,
                0x2c0010ef0ec92e72a400076c20100029ad5b08cc26f0b9e]))
              (.leaf 3107 (packHex 0 [
                0x200000,
                0x25bac80bf46c0f33f82f03230f611680b9d548020,
                0x5b44801140db3690400013a1820007c8454c8bdeeb62b0])))
            (.node
              (.leaf 3108 (packHex 0 [
                0x1,
                0x9f01119b24c96096d1c9f7df864b07930b984,
                0xb121c000000000000d81adb166e987e780fa9a64c3e84780,
                0x3090220300000000000000166f6ca4ac90c56ffeaf0f8152,
                0x65b2182858f095d66e36827f4890063000d4f1420034dd,
                0x520a07d58131d80000de881000537fb40509a15460880000,
                0xe83080048a74d35e14bec1404088000f4a093516c1f7d626]))
              (.leaf 3109 0x100023d093b515319fd10)))
          (.node
            (.node
              (.leaf 3110 (packHex 0 [
                0x20,
                0x30250b30b7e1b712180004b820100031fd947c735485dc2]))
              (.leaf 3111 (packHex 0 [
                0x400,
                0xab9361461f4bf88d2ed4205b001cd306020,
                0x36d428ad5c3d0d8c6000007c182000397af6c3b07d9737a])))
            (.node
              (.leaf 3112 (packHex 0 [
                0x2000000000000002db5aa4,
                0xe52c45f7469383b02de00e99630200047bd3fef7720b4116]))
              (.leaf 3113 (packHex 0 [
                0x10d9db,
                0x2650faa1023484200f00024aa281000e3db983039466a3de])))))
        (.node
          (.node
            (.node
              (.leaf 3114 (packHex 0 [
                0x80000000000002,
                0x28e9be500f3b667cf1d28021b81de01201a100edf68b0298,
                0xd0b2fcfe69803b0008d70a0800655d1d8a377a8262880002,
                0x28304011b019bdedcf95e75c408400020479cad30235711a]))
              (.leaf 3115 (packHex 0 [
                0x40000000000000007a1124de4d9a956b5f7d60424010f,
                0x5460200137cce7ebd6878b4d410200030e83c1d3fedaddb0])))
            (.node
              (.leaf 3116 (packHex 0 [
                0x2ac512,
                0xe589982fab1ae0e018c0054063020004106ee2d576fda732]))
              (.leaf 3117 0x2005e4639a1680e9f1ba4)))
          (.node
            (.node
              (.leaf 3118 0x5c72483eecaabd08e)
              (.leaf 3119 0x4bacd59adfc0d754e))
            (.node
              (.leaf 3120 (packHex 0 [
                0xe00000000000fe807425064667f1c3a1cda3e3704e8059f,
                0x4f92180000000000000c7f4ddf424754cae311dc942a0296,
                0x138731c2d40a15fef061092ae05e00ae0021ea182000780,
                0xecfd37a63b4e8b0001d70810004d5a6e15f6279377a00001,
                0x9830800281fc8229a6b59aeb40870005b95d11fd07e2e81e]))
              (.leaf 3121 (packHex 0 [
                0x249c6b,
                0xd751b5d9a81fb2601980057da30200210eab14d20a86f232]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 3122 (packHex 0 [
                0xe000000000025afe55d8b7ac4f410567323863ec5ea87ae,
                0xbe1218000000000000150a528447af3ec1f97bc4c42f830a,
                0x198511c2f76c9a28c6e37c11b49400c7002a62182001a36,
                0x3389364dabbab5000233081000375d29c42df73064280001,
                0xd0308001effb5c81154d055d8107002034c12d4f32948622]))
              (.leaf 3123 (packHex 0 [
                0x300000000000019b0e7275e74b705fb01,
                0xa8df0e810240a3e24804010ed369505eba991b9000f80018,
                0x2050400ad0c333a4a616cec5c1030003a612eb216b48cd84])))
            (.node
              (.leaf 3124 (packHex 0 [
                0x200000,
                0x2a2915c90d32e7308e8295076063c021a487020,
                0xef0702e2948e8a2fc0000861820011714763bb520cb46e]))
              (.leaf 3125 0x400025b242c13a05789c2)))
          (.node
            (.node
              (.leaf 3126 (packHex 0 [
                0x10000000000000004d4925,
                0xd473fea8c344519022c0092e230100027f13bb4bc3c0d300]))
              (.leaf 3127 (packHex 0 [
                0x151244,
                0x7acc56feb184b0001ac005f20301001194d33fbf3ab8b9a2])))
            (.node
              (.leaf 3128 (packHex 0 [
                0xc00000000000179,
                0x4e3a9da66b879a0e1aee962682fa02723c90140000000000,
                0x990b06d52a6256921c26bc0af0035ed0c100f0615ff1,
                0x8f66bce85180280004a48a0c0129b84c70b79418ec680003,
                0x30306005a9a9097d167b71bec1060002b8c2aabefeed7880]))
              (.leaf 3129 (packHex 0 [
                0x60000000000016c39c,
                0x431193e51fd1d2b744d1581bf419914480a0000000000000,
                0x3a84a697f712cdff8fd1b20ec0c80043620e100517ba149,
                0xc51a74d68e802c80058c8a0c00138a5f3b01451436380003,
                0xa8306001a832538ab75c236341060002eb662cffe891d37a])))))
        (.node
          (.node
            (.node
              (.leaf 3130 0x100045e2efee94c9d2bf6)
              (.leaf 3131 (packHex 0 [
                0x20,
                0x16d5fe10c8eee791cc0005aa20100032f29e3fd26530dac])))
            (.node
              (.leaf 3132 (packHex 0 [
                0xc00000000003b02850,
                0x32330ece1ce1ebdb8db22e36c44e5cec9140000000000000,
                0x75f1688d54468b07e89803616015e00ab5a8e21a5b4e9fb6,
                0xe5de0c54e98046000bb58a1800c26f4cf3f4735fd0a80006,
                0x6440c0002fb243973d2362e8010c000e5d57d01b56a9c5e8]))
              (.leaf 3133 0x3000417467a363d5a9d62)))
          (.node
            (.node
              (.leaf 3134 (packHex 0 [
                0x140000,
                0x15249fb8b17d51d0baa4e80cc48857904407e2020,
                0x1719ec26211bbb951072580f3003b07181,
                0x800a11c7356216141f9a000199880c002659f993f44c89d3,
                0x682060010f50faa7dd2608ecc0850003b137ce4575f8812a]))
              (.leaf 3135 (packHex 0 [
                0x140000000000,
                0x573362ebb37e8dab84eb58c3fe3b857986c03e9224000000,
                0xcc22becb31f4c94a69c058e43c844302cd17204000,
                0x837312fb367f44637b44f83d035001298838,
                0x762748c89af854c0e015c014a003dba30601181e8a2752c3,
                0xabd9520080000cce2850018be7cc10e9d8cf314000154102,
                0x8006ba8bd11c41cc08f200002306180094e3f0b479878091,
                0x5820a0007c87065f6e328fdc808a001d6a9c5cd61338889a])))
            (.node
              (.leaf 3136 0)
              (.leaf 3137 (packHex 0 [
                0xa000000000006179de,
                0xab6f192cda308d899131dc2bd03607d49100000000000000,
                0x53de483d0afcef62324de20f40d4004a688e1803cd6ecc7,
                0xaa36e029cb80200003338a14001cfcc520de2d8e07080001,
                0x1830a0002a958229bf7418e4008a00046979047d8b43ff46])))))))

/-- Kernel-checked Algorithm 1 certificate for `3074 ≤ b ≤ 3137`. -/
theorem certChunk_048_ok : ∃ node : CertNode, verifyNode node 3074 3137 = true :=
  ⟨certChunk_048, by decide⟩

private def certChunk_049 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 3138 (packHex 0 [
                0xa000000000000b49069cc5ceac8139,
                0x23654122442bd0220b5901000000000000000070fa29d9f0,
                0x59fc08affb4079801d888c0c024b4a99e3888f0ebac8000c,
                0xcc4060013db6ebe6908470120105001bfed134d57b7438fe]))
              (.leaf 3139 0x20aa9216be3c826ba))
            (.node
              (.leaf 3140 (packHex 0 [
                0xc00000000008ac7fb4,
                0x286d94a898418b3c79d22e36d44e879c9140000000000000,
                0xf84cbd153d8722bdcc1de3e16015e80aba50e207d159ba4f,
                0x3b09d51b048046000bb90a18013d07b5c28c9ba0c2580006,
                0x6840e01b7c13e3fd56db7a02410c0005bd759a167bb52866]))
              (.leaf 3141 (packHex 0 [
                0x200000,
                0x981dcccf1d1696341f1a7509a090403e11c7020,
                0x85e4c9bad17c08d3c0000b618200052152ad991d4bf216]))))
          (.node
            (.node
              (.leaf 3142 0x471cc0fd1d55d0160)
              (.leaf 3143 (packHex 0 [
                0x6000000000001930a2,
                0xfb1b1cb4fefad35433915a1c0419a9ac80a0000000000000,
                0x2a2898362a96407284c88b60ec0c80043958e10747da7a71,
                0x73096e1fc802c80058f8a0c002ce3473e60a4584a480003,
                0xa830600216e74752ec0d86c081060003a8083ffa41eba268])))
            (.node
              (.leaf 3144 (packHex 0 [
                0xc00000000000333,
                0x7b897cf251cf14f539923e2682fc0274e790140000000000,
                0x31886947772cf052dae1d40af00361c0c100ce2e02b5,
                0x85ea107aa800280004a78a0c00501df2c9fce2747d400003,
                0x3430600026058afbe4d7f55a010600028bb07049665a97da]))
              (.leaf 3145 (packHex 0 [
                0x100000000000049c1ec16b86a,
                0xfa59dc64bb2b88b0a5207b5ae402001b692dffbfc6eb236a])))))
        (.node
          (.node
            (.node
              (.leaf 3146 (packHex 0 [
                0x200000,
                0x52e19b4bb979981222b5ec6af1a024502784608020,
                0x3c57691cf00397368000244202000607279fd47fe1c93c]))
              (.leaf 3147 (packHex 0 [
                0x10aa6d,
                0xae746fcc5e248ea00fa002700281000a0dd161f69b96a982])))
            (.node
              (.leaf 3148 0x100056c0cea9f1a55fc1e)
              (.leaf 3149 0x20002b632effcd278655e)))
          (.node
            (.node
              (.leaf 3150 (packHex 0 [
                0xe0000000000672e,
                0x64b0522ced200a2b5e5cfe3f05f287c06192180000000000,
                0xc7995e990091554c33d0e8c2f830d019b5e1c28000000,
                0x172c92df47f4dfe78b8da80c8002aa3182002d4b,
                0x5c55b9dc53537a000235881001bc4eb3a4e2265d8bf80001,
                0xd430800192caf7df9e78849441070002e0ccef3a2c43cfb2]))
              (.leaf 3151 0x5988f891462a841d2))
            (.node
              (.leaf 3152 (packHex 0 [
                0xe0000000000402073c561044f68e857156fea3744ef85ae,
                0x131218000000000000178bf6b3665caf6d55eef36c2a829a,
                0x13b1e1c2aebe5978ddda6668a1f600af002225182000d2d,
                0x25feac14af95c50001d98810001dbe51880c85a1fa880001,
                0x983080014e62e04b6fd5a070c0870012dd01e5e4f6b59d9a]))
              (.leaf 3153 (packHex 0 [
                0x80000000000000129eebc0b1,
                0xfdad269a3661841039c0156c6381000277b191db805f1dc0]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 3154 0x280f944f81b90dc9e)
              (.leaf 3155 (packHex 0 [
                0x20,
                0x8ac12c126624fe05800055e201000e086f6f4fac35af1a])))
            (.node
              (.leaf 3156 (packHex 0 [
                0x10c9e4,
                0xe427fa33443917a00e0002074281007254e3f3fb371f1076]))
              (.leaf 3157 (packHex 0 [
                0x35a6d8,
                0xbd724f78e38b9d6013a00393e30400508ab57a0326826ab2]))))
          (.node
            (.node
              (.leaf 3158 (packHex 0 [
                0x57325c5e260a91ec1373002ac0083,
                0xcc602000a9170e2d9dfc9a25c10200087776e8f5d5c9d11e]))
              (.leaf 3159 (packHex 0 [
                0x10000000000000001bc49d,
                0xe14f6505961c6d01fe007f503010002cca98b1d1696419a])))
            (.node
              (.leaf 3160 (packHex 0 [
                0x200000,
                0x306e6190cb8605a63ae84d2511b627082c91608020,
                0x2e9e8f3c6b11c0b7d8000268202000271e27edc1d22bf66]))
              (.leaf 3161 (packHex 0 [
                0x211715,
                0xe3cfa5d4c26d35a00ce001c3028300030eb990b8f294e55e])))))
        (.node
          (.node
            (.node
              (.leaf 3162 (packHex 0 [
                0x800000000000c3ec140605d5c76a89,
                0xeea5ef639853d06459f120c00000000000000130bf968887,
                0x35f43f5cc0c08000200c8c080081093dac5f76168c800005,
                0x1c404000168c05bdee074438c0840003f8eaab6d38e1134a]))
              (.leaf 3163 (packHex 0 [
                0x200000,
                0xc3bd8e28f8d798526feb6881721c346c48d9649020,
                0x472623ae6f2cac8ff400031420200070b8f5f3b1595e44c])))
            (.node
              (.leaf 3164 (packHex 0 [
                0x1,
                0x12c0361947ada4bef333bafb76a4b87ab8bd6c,
                0x8921c000000000000e516a02b2e000acbfa473ebc3f04850,
                0x31702203000000000000000d6883fc573feeebcc30528155,
                0x67391828b0c24ef745bac21dc880064000d78142004d50,
                0x55f606fab802b10000e0881000c6b7f36eba0aff69800000,
                0xe830800b7c971d72dd93b194c0880021d57705a4688a0d50]))
              (.leaf 3165 (packHex 0 [
                0x50000000000078b2d7,
                0xc06eebddc2914ef082f1f42f1c3cf9949080000000000000,
                0xe2420b1e916332705ded1e1000e10051f08e0c00fbc9647,
                0xc2c8c039a500218003708a08007d8f811a9002428f700001,
                0x243040006708fa49ae7c3f93008500145464746cd84250fa]))))
          (.node
            (.node
              (.leaf 3166 (packHex 0 [
                0x8000000000000acb3034b24c,
                0xf8c4cc6cbb786b073c0443ac3810003e200f1232d08afc6]))
              (.leaf 3167 (packHex 0 [
                0x200000,
                0x3b91e1c8a39665944a10184031ca2980315dc89020,
                0x591b2070844c3e288000288202000232039124e3f022f2])))
            (.node
              (.leaf 3168 (packHex 0 [
                0x1000000000003eb1b1b5e17beee029b,
                0xb84e7ee410633084df11218000000000000002e89ebeb092,
                0x35eddb381a409100278e8c10006d508edfe97d5a87f80005,
                0xe0408002b75d4da19d48a06780880003528653f3e96672be]))
              (.leaf 3169 0x23102c590df668fe8))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 3170 (packHex 0 [
                0x400000,
                0x198dd119f1aba9aebec6b307a068002411c7040,
                0xc7ca5d76f67192f2800008a1850007bd11c0b4e989a664]))
              (.leaf 3171 (packHex 0 [
                0x200000,
                0x1f0f254659fd774a7051286113017781316848020,
                0xd56efc25af68dec000001921820006913f312b086d14da])))
            (.node
              (.leaf 3172 (packHex 0 [
                0x140000,
                0xbab4a8345fda8e0000fe017ac5c07a90772292020,
                0x4cbbb319b6da3e2b2df07813f005c60181,
                0x80100316f841833171fc00023d080c0049bf43f59ab29a24,
                0x582060012e3a3de16c2237bc40850003a024b6dbaa2dea08]))
              (.leaf 3173 (packHex 0 [
                0x9000000000003926444ca40fe594a4e89,
                0x7c1319a23b4266c2c80c13760bc4eeac2ad4fd3c01a4003a,
                0x3450a0020b7ccaa41c0a0f6901090004e002f76b039c9afe]))))
          (.node
            (.node
              (.leaf 3174 (packHex 0 [
                0x20,
                0x18134b164d7b630ddc00048e20100023495a4deb74b47ca]))
              (.leaf 3175 (packHex 0 [
                0x300000000006d7caf975c81c9fcabe4dc,
                0xd49f22435784b50549045edf334bad859b02ccec0224005b,
                0x28502010abb70fa992b02c30010300373c2b67486a6dfd8e])))
            (.node
              (.leaf 3176 (packHex 0 [
                0x400000,
                0x9be2dc08554e46e87eed0ce512e175012e47c8040,
                0x4ae38b01f458382a2800019018400044ea3fa6c5e65e656]))
              (.leaf 3177 (packHex 0 [
                0x800000000008cd8bcae1eec6,
                0x923f536719138f717281da108481000979c0d2166ceb843c])))))
        (.node
          (.node
            (.node
              (.leaf 3178 (packHex 0 [
                0x100000000000000013227d,
                0xf07d6a3cb7844fd023000953e3010014d75f2a7023a716d6]))
              (.leaf 3179 (packHex 0 [
                0x20,
                0x2e82db01555a3c0bfc0008162010003aca7f77c1bfaa2f6])))
            (.node
              (.leaf 3180 (packHex 0 [
                0x400000,
                0x15f0e75ddf5e1b651ac4d707e06ec027ee47040,
                0x2f8733c6c1011ecbc800009218500072ac963a4d1df75ac]))
              (.leaf 3181 (packHex 0 [
                0xc00000000000000ce9049d42df8d7,
                0x6a8972661000df0051008e1000c3eccacdecf60bee100009,
                0x7c40800119d50b20ba254d5f808700066f53ea0d1bd53f06]))))
          (.node
            (.node
              (.leaf 3182 (packHex 0 [
                0x20,
                0x3a322ef97478d25c2800058a20100027b87caef3fa8d798]))
              (.leaf 3183 (packHex 0 [
                0x200000,
                0x17b74849e66d26945985ca5b716e1e581d4dc88020,
                0xf451e80c76d44d06c0001f41820005ac11b81eb8374dba])))
            (.node
              (.leaf 3184 0x3d890e1d954e279e2)
              (.leaf 3185 (packHex 0 [
                0x40000000000000006ce686cd11aa6fa38587e02b80087,
                0x906020016c1785d93a0d0e64c102000c5492ad06d57e207a]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 3186 (packHex 0 [
                0x6000000000000011e2c8a79094651,
                0x174afe3213812a8083658e08001f8f8bfe71144c0348000d,
                0x18404000966a3038bd72702680830003d9ab1d223cb3ef78]))
              (.leaf 3187 0x51f9702297bdda39e))
            (.node
              (.leaf 3188 (packHex 0 [
                0x2000000000000000608481,
                0xa971570e51a81cb02140089243020004a21f166f193a68d2]))
              (.leaf 3189 0x100025ad5b8779dc6a24a)))
          (.node
            (.node
              (.leaf 3190 (packHex 0 [
                0x400,
                0x1b47c140fa4d2133337c7e058401b7046020,
                0x1272c79eed2d5a6e2c00007818200156d9be1501e9583f4]))
              (.leaf 3191 (packHex 0 [
                0x80000000000008fff4522609,
                0x96fcfe3c9a2188509be07014e40100077cbb4413f6d294c2])))
            (.node
              (.leaf 3192 (packHex 0 [
                0x120000000001ead6b286c8bb656,
                0x5c168a20ed64a87870b79939220000000000001df1bcc26c,
                0x4c868e37290ea3c44851703c48920380000000000000a91f,
                0x84d584638acdac96c83f0370013cb23862c8942d84f647c,
                0x1f698a012a0033fe3050022a4250bc2c014cefe000444102,
                0x801a744ef81b79df1036000059861000011ed9c8c3d08d7d,
                0x5820a005edc3b74ea666a10e4089000dde724d67ad3c41c0]))
              (.leaf 3193 0x52d74bafd2bb34a8e))))
        (.node
          (.node
            (.node
              (.leaf 3194 0x10007ad743f66bffdcde6)
              (.leaf 3195 (packHex 0 [
                0x30000000000002b3e9d9891e3f12f4fd6,
                0xd3af11414740f2f608040611dcfcd57a2e1895d40120001f,
                0x54502000101d0f1735a2a3e2410300069f46f93236137c42])))
            (.node
              (.leaf 3196 (packHex 0 [
                0xc00000000000009ba9fd477677203,
                0x78d2542e16816c00b6f90e10006e1d45c6440111a8a80010,
                0x54408001e4db8c98c8da1ed0c087000fb9f25986fc624908]))
              (.leaf 3197 (packHex 0 [
                0x6000000000000010c7af3788c161b,
                0xf414bbf61000e000517b8e080015e0e7f631f78cefc00009,
                0x844040022229b9abb8757e6140830006d1ef94e036b72baa]))))
          (.node
            (.node
              (.leaf 3198 (packHex 0 [
                0x80000000000092a7422bf136c5dd5c,
                0xb79b2e23b056a06a01e920c000000000000006c5887e780e,
                0x601c9bb667c0830021610c08006c8f7eba648e717fd80005,
                0x404040000fae0a9f623c5e2080840007d15e9fdf0a1810be]))
              (.leaf 3199 (packHex 0 [
                0x106116,
                0x9320304252eda8600dc001f522810035bac74eb9c61cc8ba])))
            (.node
              (.leaf 3200 (packHex 0 [
                0x400000,
                0x1126d10ba1af3664d7aeb3c90ec10780a963c8040,
                0x6ec7a595fe7259bbc00012c1840003317863a26b81bc6c]))
              (.leaf 3201 (packHex 0 [
                0x80000000000000,
                0x17b2179144acbcdf1bc05ee13812780810f8e0c05e67cced,
                0x35c8975a6280290004d58a08000f266f38ad8a77d0800001,
                0x7030400294418b0a9ce4cb2540840004341fcc005b9ffbaa])))))))

/-- Kernel-checked Algorithm 1 certificate for `3138 ≤ b ≤ 3201`. -/
theorem certChunk_049_ok : ∃ node : CertNode, verifyNode node 3138 3201 = true :=
  ⟨certChunk_049, by decide⟩

end Papers.arxiv_2406_06191
