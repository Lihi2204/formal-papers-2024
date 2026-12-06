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
# Algorithm 1 Kernel-Checked Certificate Part 16 (`3202 ≤ b ≤ 3457`)

Kernel-verified (`by decide`, zero `native_decide`) Algorithm 1 range-search certificates for
`3202 ≤ b ≤ 3457`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06191

private def certChunk_050 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 3202 (packHex 0 [
                0x600000000003afc4001785a4680e05628,
                0x71fd24439c0559f7c908761a3c81db399d5b094802400063,
                0x405060022226a928b7370c62c10600031a0a5d3c234a2eda]))
              (.leaf 3203 (packHex 0 [
                0x8000000000000d9b5ea377c7,
                0x40f61f64cb2188709ee073ae24010006030e7723b1dba31e])))
            (.node
              (.leaf 3204 (packHex 0 [
                0x20,
                0xa0d2bc277456cda2b0000a2c2010002fc7301880a3cd30a]))
              (.leaf 3205 (packHex 0 [
                0x180000000000000c30dd3cf2f,
                0x405d49b3a3c9855052e0272aa38300050ad524167b23af4e]))))
          (.node
            (.node
              (.leaf 3206 (packHex 0 [
                0x20,
                0x66df15c5475add51c00069020100023ee2bd53ce1af686]))
              (.leaf 3207 (packHex 0 [
                0x20,
                0x14d47e2016f61d6cd40003962010008c4ab5db10ceedb82])))
            (.node
              (.leaf 3208 (packHex 0 [
                0x200000,
                0x674ee4df820d4118ff2b1c90b40b3c0598a47020,
                0x2c7f08b74c3782ccb80000da1820002d5a7243ba80e3ade]))
              (.leaf 3209 0x1000677515f3c8362b786))))
        (.node
          (.node
            (.node
              (.leaf 3210 (packHex 0 [
                0x500000000000d787b6,
                0x8116fe8ab5976c11a8d1c028442ef2509080000000000000,
                0x15ead62ab2fc7276a8172e0e80c60042718e0c03161244c,
                0x24f21a5a64001e8002f00a080005b41d7f8e5d4199780001,
                0x83040018909b0a625f16f11c0850005525c39c0760ffb46]))
              (.leaf 3211 (packHex 0 [
                0x10000000000018fd67f8b015430a91c2ddcec636c4e,
                0x40597ba101c00000000000033db1f4ca57aa221842b110c2,
                0xf830c019a441c30000000000000001f6b83c74d4c7eb3a80,
                0x5b80f3003ac8182810bdc870c5e8a4a6009004b00086c142,
                0xb48b15ed83efa6e8b00009a081000335b945e11c4c164,
                0x78208000937e3a678f8c5e28c0880024d6f942eeb7821ef6])))
            (.node
              (.leaf 3212 (packHex 0 [
                0x400000,
                0x3a8451795d6f1140b1a881084076802cbf87040,
                0x107b9adb7513c9c74400009a185000238f830bb6b230b2a]))
              (.leaf 3213 (packHex 0 [
                0x140000,
                0x6023a4566436e235de99444644c85ec04d9922020,
                0x2d5be3f418b4a0b04fbcd8103004187181,
                0x8004dc377713c607516e0001ba880c000c17aadf3fbe86d4,
                0xd820600a3e2d1aacf67d3e60808500025996967457ef902a]))))
          (.node
            (.node
              (.leaf 3214 0x20f3417d08dc8d3e2)
              (.leaf 3215 (packHex 0 [
                0x198106,
                0x5193b7e1f4fff720150003f8e30100027025f568ad0e5e8e])))
            (.node
              (.leaf 3216 (packHex 0 [
                0x60000000000000f12d1691d1497c9,
                0x1d1c0d361a81c38105db0e0800b204aa45f1a27018100014,
                0xbc404006dd098dce95ec6070c10300020f289db0d0933578]))
              (.leaf 3217 0x22188f85bb8cfe81a)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 3218 (packHex 0 [
                0x60000000000000723e98880b5dce4,
                0x944bac7a17817d80c5ed0e0800979b4074db7a56f2700011,
                0x3440400159944cdeca31a003c1030002308840a5ed8b069a]))
              (.leaf 3219 (packHex 0 [
                0x80000000000007,
                0xd29b633b2652205b6781fde1d820e0151d3100c4340b3396,
                0x680c0bb550803f8009f30a080068863e11725aa0e9680002,
                0x58304000aeb603d94a37791940840004c9aaa3ed2b719618])))
            (.node
              (.leaf 3220 (packHex 0 [
                0x200000,
                0x313f441d909502c60e80494511e159810a0cc8020,
                0x2789731f0da967aa0000178182000788a21d12bf31605a]))
              (.leaf 3221 0x50002f2a770633557dc86)))
          (.node
            (.node
              (.leaf 3222 (packHex 0 [
                0x20,
                0x686f3f8c4eb02c97e400072e2010002a6b02f12b94236a6]))
              (.leaf 3223 (packHex 0 [
                0x19d277,
                0xc1ce0f80a35c0178004d2230100042d91a155bac1fde0])))
            (.node
              (.leaf 3224 (packHex 0 [
                0x458fbce29002092896a880260006c,
                0x8060200029a53faebc01758a4102000422b8645f595f94de]))
              (.leaf 3225 (packHex 0 [
                0x200000,
                0x5df60017fb7ab4653550f370d80e9408a5547020,
                0xdcd7f118d849257e400010e1820003725af29bf577304e])))))
        (.node
          (.node
            (.node
              (.leaf 3226 0xa7dd2b63f041fd99e)
              (.leaf 3227 (packHex 0 [
                0x4000000000000000619f33f0180c3b60e042604b0014e,
                0x4c6020023dcc74f959179ed3810200053528d155ed43e0ac])))
            (.node
              (.leaf 3228 (packHex 0 [
                0x2000000000000000ba35a5,
                0xbaf693aae99d7d302cc00e040302000727116127bbd4cff2]))
              (.leaf 3229 0x300040d68a68ffc8f2faa)))
          (.node
            (.node
              (.leaf 3230 (packHex 0 [
                0xe00000000000503e2362b1e3748f088beb2762fc409840f,
                0xe8101800000000000004b762fda32781e639d0b244258230,
                0xec481c29e18f13018f222fc9df40097001ad71820002c8,
                0x65618801f55557000186081000a0f1f44c7fb4add1680001,
                0x60308002122fb5bec02dcc8cc0870002f5326f8fe78dd216]))
              (.leaf 3231 (packHex 0 [
                0x600000000000001377051ab3efafb,
                0x594f7a9e13812b0083aa8e080045f19762aa3c762d00000d,
                0x1c40400212b8fd614909b2f4c08300030ba7713c034dc99e])))
            (.node
              (.leaf 3232 (packHex 0 [
                0x200000000000000012dbcb,
                0xd2587ec0684379901e60075c030200022582d1623d648736]))
              (.leaf 3233 (packHex 0 [
                0x201660,
                0x58d8b6f40c0525a00960010d22830002d923fcf28ac34662])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 3234 (packHex 0 [
                0x200000,
                0xaa65c8dae9901b9d414a1f09208640370f07020,
                0xbb14469d1c28e13900000aa1820003e3d0bf39a20345d2]))
              (.leaf 3235 0x4363d956da6b64cf4))
            (.node
              (.leaf 3236 0x1000391b03bcfafb4884e)
              (.leaf 3237 (packHex 0 [
                0x600000,
                0x162781fa2b0c3fa6b78f98970de0f340945a47060,
                0x2524b5d35af275de3000011818700074abd78ce451c68a6]))))
          (.node
            (.node
              (.leaf 3238 (packHex 0 [
                0x200000,
                0x2a152cd322a9a5c58686cf10ba0bc8060f087020,
                0x48db3075ca3e326a00000e21820003c901116b6a74674a]))
              (.leaf 3239 (packHex 0 [
                0x20,
                0x1aef3fdfac2dc50fe800063a20100031012fae56ec8eb30])))
            (.node
              (.leaf 3240 (packHex 0 [
                0x8000000000000f,
                0x249199215adb7496aac744223c2b0020fe2900c820d77773,
                0x311a4fc42804d800de68c08006ddce5d6ae3743e1e00002,
                0xec30400109062b5bf5f8ec19c0840003a02b973893a17676]))
              (.leaf 3241 0x3a2f1b4dc459242d2))))
        (.node
          (.node
            (.node
              (.leaf 3242 (packHex 0 [
                0x200c7f,
                0x465f2035f3cc89a0092000fe82830002aa8e85177a34db48]))
              (.leaf 3243 (packHex 0 [
                0x6000000000004bd3fc,
                0x2b63259e9bbc7f5e8c319422fc25254080a0000000000000,
                0xee2d683ad073a68274b1fe10c0f1005be58e101a7b10a2f,
                0x4fa1407386003380071a8a0c00bfde046a202b64c0080004,
                0x6440600925b066c46305539c410600092a7abea4bce4c3e0])))
            (.node
              (.leaf 3244 0x100038e7abd67e681a8f0)
              (.leaf 3245 (packHex 0 [
                0x180000000000d4fbe50166c1b2d5451,
                0x22f4e6e47c71e0a73da122400000000000000530f0ab08d1,
                0xae69179e20c0a1002ef58c1800116ad1024da65af3a80006,
                0x9440c0019af93babe7f98955808c00094cb78435014bd5da]))))
          (.node
            (.node
              (.leaf 3246 (packHex 0 [
                0xa0000000000000738cdc3e751392f4,
                0x3bd05da1bc1e20123ef8e1000000000000000047555f0ea7,
                0x7219fe018e405a0011e90c0c00099f9214b583dd1a500008,
                0xc8406002bfe0810a45dfb027410500027c6d956ca6d34092]))
              (.leaf 3247 (packHex 0 [
                0x140000,
                0x38dddb7eb84338c888941c97c4a05a6047bde2020,
                0x1d9ebdeb061be38659f4d80fa003d84181,
                0x8022a2ec06aa14959c180001a6080c002f0d8a68c22288eb,
                0xd020600224c024540c4e66b8408500105f2de37828b38240])))
            (.node
              (.leaf 3248 (packHex 0 [
                0x140000000000,
                0x2bb7f6a678ba0189d5262102763cc5a7071e811224000000,
                0x1bef06738cf3c9d7be8defac643d846202efc0204000,
                0xa2a30ff665eb320234c7183e036601361438,
                0x7993ca32f1405ec209ed60150003ff230600964477fa3780,
                0xad39880082000d302850047462373ef24c8585a00015c102,
                0x800a9bbf83a2d40572130000238618029b3690cd6a1d109d,
                0x20a0018cd80340f2b4f0b5c08a00054f421e62d36ac40a]))
              (.leaf 3249 0)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 3250 (packHex 0 [
                0xa0000000000223c709,
                0x73fd39e36f0f7ac393f1e62d3c38fa049100000000000000,
                0x6bf40411094f3e3a5ba2d60f80d9804d8b8e1803283d7dc,
                0x13f6d09445802080034c0a18010b99436dd14e3f26780001,
                0x1c30a00155513ba1b0f4a667c08a00029033ba0105c4bec8]))
              (.leaf 3251 (packHex 0 [
                0xa000000000000dc9bb85c668887770,
                0xe23b40e2502d3823e681010000000000000000993a22219f,
                0x34f39b343fc07d001ec70c0c006817479fa09758e6c8000d,
                0x30406000518c55e275b24bfdc10500087ac0c1e66b6eb544])))
            (.node
              (.leaf 3252 (packHex 0 [
                0xa0000000000001,
                0x682161d18d08b3f1e6485e1bc1e281244b8e134041e17d1,
                0xfb8630f554805a0011ed8c0c0013845dac70e41653400008,
                0xc8406004ad56e82d7a8b4db2410500035128ab830c44c77c]))
              (.leaf 3253 (packHex 0 [
                0xc00000,
                0x58e227625bcb6446c4a80f83ab23e390053cac890c0,
                0xa4b7733795a4cd46400034c20c00021adac26e38b02f84]))))
          (.node
            (.node
              (.leaf 3254 0x36e3fcf00a7fcacfe)
              (.leaf 3255 (packHex 0 [
                0x60000000000014967e,
                0x8e100a2758555a5f087196230c25429080a0000000000000,
                0x97ad5692d9ad0255f7924210c0f1005c1f8e1009e52253e,
                0x2869c967a5003380071e0a0c0047955fd4037a4b1e780004,
                0x64306003abded71f311aeb328106000214116ef3c82618e6])))
            (.node
              (.leaf 3256 (packHex 0 [
                0x103cdd,
                0x22ccd2465d3700600aa0014a2281002d200d437822f2725e]))
              (.leaf 3257 0x1000201f73e28c8a8b348))))
        (.node
          (.node
            (.node
              (.leaf 3258 (packHex 0 [
                0x30000000000006f2c82d717963d37710b,
                0x9e3f11e158c10929c80401996f3aa9299d152690012c0021,
                0x2c5020006ac5b5418647691b8103000bf6c548a5bc4f65a4]))
              (.leaf 3259 0x9cef04e194d98543a))
            (.node
              (.leaf 3260 (packHex 0 [
                0x40,
                0x323f7bfd221e2e0f900004ac20300028d9086aa94f48376]))
              (.leaf 3261 (packHex 0 [
                0x600000,
                0xc78cb5b2d5f5b37444577ff0e00f4409544c7080,
                0x1144cc97c4f43d91d140001181860003d26f088d2ccc3b54]))))
          (.node
            (.node
              (.leaf 3262 (packHex 0 [
                0x400000000000000069868da1b154f083fb7ae03d800f0,
                0x186020026ad70be7145d8547010200266cff18e38dd71670]))
              (.leaf 3263 (packHex 0 [
                0x4000000000000000f5a35a08b021ac92752fa04d80161,
                0x3060200255d5b6597c0bce2141020004b49ca266e44b62aa])))
            (.node
              (.leaf 3264 (packHex 0 [
                0x800,
                0x11ca22a9e515f0af7e8fa2058001b4e46040,
                0x158306e933b62ae97c000078185000543722addc916cd96]))
              (.leaf 3265 0x100026fc19c049d34adf4))))))

/-- Kernel-checked Algorithm 1 certificate for `3202 ≤ b ≤ 3265`. -/
theorem certChunk_050_ok : ∃ node : CertNode, verifyNode node 3202 3265 = true :=
  ⟨certChunk_050, by decide⟩

private def certChunk_051 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 3266 (packHex 0 [
                0x565c2b3ab07b6a94788f402880078,
                0x346020026b90700c0d86685b01020002f381ba7cf3ee6c16]))
              (.leaf 3267 (packHex 0 [
                0x200000,
                0x169f45be195a46541a288f309e09640427187020,
                0x2959c1ca9ba36f4600000ba182000f622fdc4cf0477580])))
            (.node
              (.leaf 3268 (packHex 0 [
                0xe00000000001843,
                0x9664881e88cb69c6c5288a300410841c2410180000000000,
                0x2603ac484d9895a5ea4487425823300ee981c28000000,
                0x101531a739df8bf7d6a4f8098001b0d182000de1,
                0x69f4170287902700018888100242c3b17b34373f43280001,
                0x6430800b5ea4243561ca7e78808700026d0bf11cf7cf4fbc]))
              (.leaf 3269 (packHex 0 [
                0x1800000000015af3e24a42896,
                0xd6cb3340d3f6909197622b78e4830003dceab0d9e2f94abe]))))
          (.node
            (.node
              (.leaf 3270 (packHex 0 [
                0x40000000000000002e50edf542bdad88f4b3a02e00094,
                0x686020003ecb10422ca547c5410200024f3a3becb9fac532]))
              (.leaf 3271 0xb478b8837f2bab6b6))
            (.node
              (.leaf 3272 (packHex 0 [
                0x10000000000001aabedb02a3814ee7d,
                0x903b96a2cc3b38383f4901800000000000000065e8a88d5b,
                0x41c87d32cec0628014bb0c10006144ab8f41295f9f780003,
                0xd030a005b6011e4c3eedea77008800036a6dfb794c4c2f08]))
              (.leaf 3273 0x2906a1abdc4ca26be))))
        (.node
          (.node
            (.node
              (.leaf 3274 0x10004d1d58a64dced78d6)
              (.leaf 3275 (packHex 0 [
                0x200000,
                0xef8c8ec4fd0f5bc6fd47d50a60a0c04a7007020,
                0x68b7eb405ea6647880000c61820002ff43bb1a2cdb179c])))
            (.node
              (.leaf 3276 (packHex 0 [
                0x60000000000125257ed1705a53306e7df,
                0xe62f22e36d04e7978908b38267b6c9d5ebae61d4022c005d,
                0x84506003de91ef92e87e661dc1060003f6d7a266b9a01814]))
              (.leaf 3277 0x300023ba3cab517f6bd94)))
          (.node
            (.node
              (.leaf 3278 (packHex 0 [
                0x4000000000000000d071b30563e15989a539604980143,
                0x68602000b65accfe283407f1c1020002ee1ae84b4d4cb906]))
              (.leaf 3279 (packHex 0 [
                0x80000000000000cddf75366e,
                0xdaa4c03544f86c07420449ea3810010175d9abaacc0ee86])))
            (.node
              (.leaf 3280 (packHex 0 [
                0x80000000000021,
                0xb0796821e0482299adf092a2c039c836047900e3ee5722f4,
                0x5c49cc8ddb806080141c0c08000e5ae85de01694e3080003,
                0xbc30400069cb77ec5c42d46640840003eab0e18db68b732e]))
              (.leaf 3281 (packHex 0 [
                0x6000000000031c1ee3b31a079d17ddf0b,
                0x5e0920230ec40effc9083f8bd4b178fa5853d7dc02040052,
                0x6c506002282c2c7aa0677c22c1060003bcde02caa5db95cc]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 3282 (packHex 0 [
                0x200000,
                0x11def7c601b895e8cd1ecc7bb522635a44bb9989020,
                0x16e2df67871c1712400032220200049b7af7beac8e8f34]))
              (.leaf 3283 (packHex 0 [
                0x1c4cb2,
                0x8564e5df813599c01b60062fa301002b6bf2d18dbf947f56])))
            (.node
              (.leaf 3284 0x10003fa48fb8d6ec507f8)
              (.leaf 3285 (packHex 0 [
                0x300000000000000078f389,
                0x207aac032c1ccf7020c00857e3040002ff22e30856095cea]))))
          (.node
            (.node
              (.leaf 3286 (packHex 0 [
                0x8000000000000696db609304,
                0xd3b08db453cd88509c6070a30401000361beaff68b0b8c26]))
              (.leaf 3287 (packHex 0 [
                0x1000000000000d60d60913567de9636ea0b4163784f,
                0x885bf56901c000000000000141a9856661a4b728b6501dc3,
                0x31701a3f91c30000000000000000ce5dd4349ad4e9f8b2,
                0x7180f6003bf0182833d97ba0247ab159a7b004c00088d142,
                0x188c0d9737b1b506cd00009c081000a810d591b0e9fba6,
                0x98208002ac29e40236e5b4da40880002f6bea073a13f4762])))
            (.node
              (.leaf 3288 (packHex 0 [
                0x5000000000018366b5,
                0xcfd43ae96821309b3214336c468e789080000000000000,
                0xce5b1d32eff028184bd38a10c0f1005bf90e0c057409ca0,
                0xd555ef869680230003bf0a08001566bb8f68d73900580001,
                0x383040003ef818025ffe608e0085000478d2c4c830131bf4]))
              (.leaf 3289 (packHex 0 [
                0x8000000000003f3c94eab3d8,
                0xacfc0daa5c3389f0c840aa0b040100037b27f6139c29d8d4])))))
        (.node
          (.node
            (.node
              (.leaf 3290 (packHex 0 [
                0x300000000000123e88786ff694c0a9b44,
                0xfab916e1e501d408c80411f91cc4cdeb91aab36c01780030,
                0x6c5020009d7709eca6fffe5e410300137502e80e8c79065e]))
              (.leaf 3291 (packHex 0 [
                0x800000000000001b11a49e37,
                0x8baa1ba2cceb840038a014c6e38100078682550caf0ba182])))
            (.node
              (.leaf 3292 0x10003dbcdde3e031fac68)
              (.leaf 3293 (packHex 0 [
                0x60000000000006f4b8f1d11efab85b461,
                0xbbb9126165c119cd080808260a921d0e051043b001300022,
                0x88506002f17b43218c3a13f0010600053d38777bd5b9294a]))))
          (.node
            (.node
              (.leaf 3294 (packHex 0 [
                0x8000000000000801c0ade0ef,
                0x3fc4231ca07688609e4072ee04010002261dfafa2178d35e]))
              (.leaf 3295 (packHex 0 [
                0x100dc4,
                0xa42de6700600c0a008e000f6e281000462d77d9859f62894])))
            (.node
              (.leaf 3296 (packHex 0 [
                0x8000000000012e865e3246370e8aad,
                0xdfdcce63784fe85cae0900c000000000000001073798607f,
                0x8d647e6058c07b001e240c08006286adb2f2ea2065300004,
                0xe440400068bdff135c3bdd32c084000646aaa336f49ce434]))
              (.leaf 3297 (packHex 0 [
                0x200000,
                0x17bd7e17183fce91fb0f9f3e118c21f8235a1c8020,
                0x7ae6cfab85fdfd26ec0002221820003ae7d0edc9f1452ce])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 3298 (packHex 0 [
                0x6000000000000007483bf9e1093af,
                0xcdb2d80a1000e08051cf0e0800688e4bef15c59134080009,
                0x88404002b503da9491de756b4083000355ab5c329d55dff8]))
              (.leaf 3299 0x87a6c4bae9df84dce))
            (.node
              (.leaf 3300 (packHex 0 [
                0x800000000000c38fea10e4570df102,
                0xe370a9e31843e846b12900c000000000000004adb75d9806,
                0xa24954d3cc406d0018998c08005d4840ccb545c21dc00004,
                0x44304000cb2d672f968dabec808400038cb217c01db1f8ba]))
              (.leaf 3301 0x10027ef82d287c1b4b45c)))
          (.node
            (.node
              (.leaf 3302 (packHex 0 [
                0x40000000000000004b7556dfdcbb817646056038c00d2,
                0x9c602001152f935941abe73a01020018b05a5ed9d1d12bfe]))
              (.leaf 3303 (packHex 0 [
                0x20,
                0x12113dd9c0f8857f1c00036620100074e1f589fb9f6d948])))
            (.node
              (.leaf 3304 (packHex 0 [
                0x20,
                0x36afe23e0a5e3d016c0007b82010006d7476b7ce3629002]))
              (.leaf 3305 (packHex 0 [
                0x140000000000,
                0x1b6c0b7c6dde2957bc3b213f1c6889300a13872020000000,
                0x17f8e03684805af8158da3817000758218180ee00,
                0xca67fcac7ce0ed0002ad080c00185293a980194ff4200000,
                0xf8306003bcf41e6b452fc0cac0850004bbc8579e5309c7ec])))))
        (.node
          (.node
            (.node
              (.leaf 3306 (packHex 0 [
                0x120000000000910e5c6918ce30b,
                0xb1fe149b6e64c07be0c0648122000000000000260a7fc34b,
                0x29e5ceb533e9c2c46053703ecd8203800000000000004f67,
                0x67c8cae278766707e5840038401480238656a1cc7d3c7e24,
                0xd7bcae012e003588305007b1dbe75e6e18e844c00045e102,
                0x800bcf7fb4cfe22587df00005b0614009770785405115f9b,
                0x6820a00695fedd7b8c4f0cd28089000f8a6bb3358dc41b3a]))
              (.leaf 3307 0x957f83d20e7290ed0))
            (.node
              (.leaf 3308 (packHex 0 [
                0x202218,
                0x2d400cbc99ad68a008c000efa283000d902954d79307c880]))
              (.leaf 3309 0x20002d52426a7bdccddf2)))
          (.node
            (.node
              (.leaf 3310 (packHex 0 [
                0x105160,
                0x7b08a4eb9e7a9b000b2001668281000225147db2a7e2ecee]))
              (.leaf 3311 (packHex 0 [
                0x400000000000000044270acdbd8746e8478ba030400a1,
                0x2c60200060612394dec3b7d541020004770bc720630287c6])))
            (.node
              (.leaf 3312 (packHex 0 [
                0x6000000000005b1bdb,
                0xc610cbd91b7d087a6eb1aa259c29e30c80a0000000000000,
                0xd2fd118a19013d58e0e0b61180ff8065838e1051bdff88a,
                0x4afbd3da4b00360007b00a0c0060049a94235fbd44f80004,
                0xa840600041349f9526dc4a8b4106000267d9b25b39f39d78]))
              (.leaf 3313 0x8cceae819f0e5d906)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 3314 (packHex 0 [
                0x203604,
                0x12f3a0a4dae75c600b80017782830009470af9dfbb55f72a]))
              (.leaf 3315 (packHex 0 [
                0x80000000000000,
                0x21f6debc97667545e13ffd616c16e80b8c10e0c1f648e152,
                0xaac88eb34380300006518a080004661cafb3b85a9e780001,
                0xb83040003c339bb01dd17ef8008400031fb346b1e823c828])))
            (.node
              (.leaf 3316 (packHex 0 [
                0x2000000000000000290246,
                0xb4018359f9e319d01b80063c6302000209f2c2ca710d8fba]))
              (.leaf 3317 (packHex 0 [
                0x60,
                0x2f9e366de8ef90306400054c2050004618c92dbfed5988e]))))
          (.node
            (.node
              (.leaf 3318 (packHex 0 [
                0x8000000000000a,
                0x6536900934a9b01962c38a623c2b38214b8900d77c2fc23b,
                0x30c3159388004d800dfb8c08007947f28c330ab186c00002,
                0xec304000b3542ebfa0ca3d72408400036bd2db488aaa371c]))
              (.leaf 3319 0x2c5614e5ee84663c2))
            (.node
              (.leaf 3320 (packHex 0 [
                0x6000000000000005a618b7fab9d13,
                0xa61bbec20f40d3804a090e08000b12df579f39bdbbb00008,
                0xe84040013797685bc5e9a998c083000307440e067bb22302]))
              (.leaf 3321 0x335bb51d199ee8922))))
        (.node
          (.node
            (.node
              (.leaf 3322 (packHex 0 [
                0x800000000000014be339c53b,
                0xc48536c697b586506a403b34a38100424ebe945ed3bfeb0a]))
              (.leaf 3323 (packHex 0 [
                0x1dc041,
                0x74efa5839f0331001ca006a98301000a175b1ad6a3a685f6])))
            (.node
              (.leaf 3324 (packHex 0 [
                0x4e816147381161badc09402dc0093,
                0x60200006fb24c47177dec4c1020005609a136da96c564e]))
              (.leaf 3325 (packHex 0 [
                0x9000000000006af1438f9001a8a8873f7,
                0x4a531a6251028e55880c2075b002b385858ce8ec01ac003c,
                0x8450a00805aae9aeb7015caf8109002083347cb5c02457c2]))))
          (.node
            (.node
              (.leaf 3326 0x20cbb39e5b91108c2)
              (.leaf 3327 (packHex 0 [
                0x10348f,
                0xfbb5bdd9f41f4ae00ae0015422810004285395a089a95f3e])))
            (.node
              (.leaf 3328 (packHex 0 [
                0x201704,
                0x35d5688577359ce0088000e502830025fd20eef1d305d63e]))
              (.leaf 3329 0x2a4da3296c7d1e9cc))))))

/-- Kernel-checked Algorithm 1 certificate for `3266 ≤ b ≤ 3329`. -/
theorem certChunk_051_ok : ∃ node : CertNode, verifyNode node 3266 3329 = true :=
  ⟨certChunk_051, by decide⟩

private def certChunk_052 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 3330 (packHex 0 [
                0x60000000000000419620c322f8890,
                0x696c4126120109806c168e08002abf1ed80e9ff5b440000b,
                0x78404000c6e4373b9e662c2f00830002eb8024d630bd5a92]))
              (.leaf 3331 0x2396177d9f596e81e))
            (.node
              (.leaf 3332 (packHex 0 [
                0x454c1ea0669e3f558fb5c02d4008f,
                0xb86020000e25e37b41085142c102000a0e81b396bc2956fa]))
              (.leaf 3333 (packHex 0 [
                0xa000000000000f7f1a1436a8d85ad8,
                0x5a6207e24c2ce02370c1010000000000000000d570464621,
                0xee238b7cd6c07c001e6f8c0c003a892001a45abe2348000d,
                0x104060012a267cb388a6b12e410500032f6c703265cad7c8]))))
          (.node
            (.node
              (.leaf 3334 0x2bfc4a4ce5a00b4f2)
              (.leaf 3335 (packHex 0 [
                0x1c000000000000be37291a9eec694dd49910d44084aa0,
                0x341c220300000000000000026d9d6210cbe5cc20895f815e,
                0x6bda182830ad8a006945cdcf9710066000df3142000198,
                0xf82e61ce60c6b10000e6881000821772243e18f5ab280000,
                0xec3080026ff54eb0f6eb6ab7c0870004de00298d0ed35110])))
            (.node
              (.leaf 3336 (packHex 0 [
                0x200000,
                0x768e593f896aa1b6d6bd0bf8b1b226ac2be2548020,
                0xf340f928ebfcb9a580002602020003119f3c0d4941006a]))
              (.leaf 3337 0x30ab05a35d43d6bde))))
        (.node
          (.node
            (.node
              (.leaf 3338 (packHex 0 [
                0x20a1ca,
                0xb1df7830784441a00ee0023f42830003cf19976f44da581e]))
              (.leaf 3339 (packHex 0 [
                0x47f9d09937b37755d1b9c02500066,
                0xe8502000191f595c145e105e41020003508f78877b1621be])))
            (.node
              (.leaf 3340 0x1000de69cc22e28e432a6)
              (.leaf 3341 (packHex 0 [
                0x6e69df,
                0x99d7c02039ce4d0018e0054603080006c7aaff2cecb8a23a]))))
          (.node
            (.node
              (.leaf 3342 (packHex 0 [
                0x20,
                0x8541c5c4bafe961a78000948201000354be4be305dde70a]))
              (.leaf 3343 0x33b2856f2fa87f8b2))
            (.node
              (.leaf 3344 (packHex 0 [
                0x80000000000055552cddc83a0e4555,
                0x46aae7230441884299d900c0000000000000009963083b65,
                0x1bb099bca3406a0017828c08002501437098bf6304f80004,
                0x243040022a2db77f75f2f85e40840003666fe0995baa9df8]))
              (.leaf 3345 (packHex 0 [
                0x1043ae,
                0x353441e66bfdeec00ce001c7c28100061778090381e5f2fe]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 3346 (packHex 0 [
                0x200000,
                0x8e98793de6c0e6da642023db12816b81215808020,
                0x7df5bb89a0ca6590cc00018618200045a5348755c60b8ee]))
              (.leaf 3347 (packHex 0 [
                0x80000000000001fdaf57c31e,
                0xb4ebeee328aa86006280342a63810007c2f6df327f8cb072])))
            (.node
              (.leaf 3348 (packHex 0 [
                0x80000000000001,
                0x24270598eaec5f19f3c381e16416600b1ba8e0c3df2c897b,
                0x1ee329f2bc002f8006228a080006a6cee10042d9e5f80001,
                0xb0304000f519818e788b9d4ec08400081135df9ee5e37e8a]))
              (.leaf 3349 (packHex 0 [
                0x262763,
                0xa8a155d5c649396015800426430200027ffda3353a6debba]))))
          (.node
            (.node
              (.leaf 3350 (packHex 0 [
                0x20,
                0x326166b4c8739a3a4000470201000425936cbdb14255c2]))
              (.leaf 3351 (packHex 0 [
                0x800000000000000290c3f968,
                0x46bed4c2cabe83b032a01132838100027d3e54dd0760e858])))
            (.node
              (.leaf 3352 (packHex 0 [
                0x20,
                0xfb148eb6233c62fb7000046c20100069f8f08bad5636d02]))
              (.leaf 3353 (packHex 0 [
                0x8000000000017a0d5ba3fd0f,
                0x9cce1e7c8ec98dd13c016bbbc401000791beb83df582ad9a])))))
        (.node
          (.node
            (.node
              (.leaf 3354 (packHex 0 [
                0x4998be172a3595c030a4c038c00d2,
                0x106020005b03b368ecdf54de410200104ad15c3186310dfa]))
              (.leaf 3355 (packHex 0 [
                0x1009cc,
                0x9eb1e381df1c9a0078000b862810002a8f94962ba28546a])))
            (.node
              (.leaf 3356 (packHex 0 [
                0x600000000000165003e5f5f6a17097d27,
                0x6bc514419bc1642a4808019aa793774568b922cc01500028,
                0x505060035f1023d22b87bc3f4106000411c821c02aa11f26]))
              (.leaf 3357 (packHex 0 [
                0x400,
                0x1ec7325b853019de1f2c3e059801c0b46020,
                0x28976e7d52d1e02300000781820002a6f78f2d8b57e766]))))
          (.node
            (.node
              (.leaf 3358 (packHex 0 [
                0x200000,
                0x7ba8e329b0d4eda7c2fb4130e00f4c095c307020,
                0xf02af428b09368e48000118182000982c297caba517c62]))
              (.leaf 3359 (packHex 0 [
                0x80000000000005795c196691,
                0xcb380dd9acba87a089805af1c40100038751bcad3bd091ee])))
            (.node
              (.leaf 3360 (packHex 0 [
                0xc0000000000f69ef2f,
                0x730f90cce64d58630c324e3b285921309140000000000001,
                0xb101ddad0ceabc7a0dd23e17017500be630e21af054bb20,
                0xb1d42517530049800cb50a1800f4f3e247c24e10c3a80006,
                0xc840c003c417033c8391570bc10c0002b13d1f1b4e470bea]))
              (.leaf 3361 0x6593e6af2def25722))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 3362 (packHex 0 [
                0x140000,
                0x7fa913aeff52b63a9e3e87c4c4b85d504b95e2020,
                0x29dd4d719479baaa6a8598100004011181,
                0x800f1027e5c615d559330001b2080c002dbdfe8175f29e46,
                0xc020600042c28f2f79612187008500092ea2a92b4f26e6da]))
              (.leaf 3363 (packHex 0 [
                0x140000000000,
                0x783f5f51a35a82b15cfdfc09923e45d50780219224000000,
                0x3b9354501a632034ccfd7919c3f0482031371204000,
                0x25a4b754b075f4e4d92545840037c0142ec38,
                0x7ac880e7ecfd4a110e1c8015800423630601803f756eb1e8,
                0xb482260084000d9228600292220a6adad8762b6000164103,
                0x1ecb08e0c70635c64c000024861800a1f9b3e6484ba3ad,
                0xc820a003d53ba87acd859cec408a000944cadd537eab1c96])))
            (.node
              (.leaf 3364 0)
              (.leaf 3365 (packHex 0 [
                0xa00000000001021ca2,
                0x125f664438fb6e1351b1f22eac3c07249100000000000000,
                0x10d486122bf7ab5db1d58121000df0050c18e1806777fe4c,
                0x36d0f4d72b00210003650a14007467628f69c6067af80001,
                0x2430a0017688618e0e30cf42408a0002ac1097acf1c411c6]))))
          (.node
            (.node
              (.leaf 3366 (packHex 0 [
                0xa00000000000130cb60aad242296db,
                0x16cbae25c2ea825d29901000000000000000133f8f2cac2,
                0x4e2d4d257e408000200d8c0c0044725f9e64fe2e9a08000d,
                0x94406003ef3fc25b6fbdde9fc1050016bc6f6f89d955bb46]))
              (.leaf 3367 (packHex 0 [
                0x200000,
                0x26f03aeb4498c33006e8e88b731ea2dc03a11149020,
                0xc7151c0b3af236340002bc202000605e4cd1828b40a32])))
            (.node
              (.leaf 3368 (packHex 0 [
                0xc000000000066bd0a1,
                0x3f35ad8a541d958eaa524e3b3c594e749140000000000001,
                0x9007536600abfd563333f0617017580beb08e238e5552a90,
                0x2912ecc8078049800cb90a1800f4b89a59245c575c880006,
                0xc840e00dc363469c5e7d19d7010c00033d56366b62d3c07c]))
              (.leaf 3369 0x39c424111d0111ea3e))))
        (.node
          (.node
            (.node
              (.leaf 3370 0x10002ef5ff6b71936d6d8)
              (.leaf 3371 0x1fbfe1d5cd1cbb3468))
            (.node
              (.leaf 3372 (packHex 0 [
                0x6000000000001088201cb9468f66c2731,
                0x1f3f14619cc1659448080605638d5b3aeb4084dc01500028,
                0x68506006b14345f60896ce2281060004c5b749bf14ea08be]))
              (.leaf 3373 0x30005758905f4b6bb4d7a)))
          (.node
            (.node
              (.leaf 3374 (packHex 0 [
                0x20,
                0x3d138908439c0ca0b800066e2010007132f281f35299fea]))
              (.leaf 3375 (packHex 0 [
                0x109fb0,
                0x5e99f0c5282c9e00d8001e822810002875752e2267cb818])))
            (.node
              (.leaf 3376 0x2d0947cecbaf05338)
              (.leaf 3377 (packHex 0 [
                0x111174,
                0x802057e2be93d6e01040029a22810003be11e881043e4462]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 3378 (packHex 0 [
                0x20,
                0xa3435d57042cd9eac00035a2010006cb7c71d530e44c9a]))
              (.leaf 3379 (packHex 0 [
                0x80000000000000,
                0x9ac42c3ac3aca434d4ef00a18418f80d5580e0c0292a5c64,
                0xda184f9ed400338007088a080050614b7ec2600d61a80001,
                0xd8304001bb04a2b5640af7cf00840004be970a35e8f227d6])))
            (.node
              (.leaf 3380 (packHex 0 [
                0x400000,
                0x10ae020dad47ca20654d88b0b40b3c0599247040,
                0x28a2ccaa02af97aff80000d8184000218e6dce4bdf318dc]))
              (.leaf 3381 (packHex 0 [
                0x18000000000000047cf2fdfbe,
                0x4a648db4ab5584503e8018758383000bf814260b33b407b4]))))
          (.node
            (.node
              (.leaf 3382 (packHex 0 [
                0x8000000000009cf3fef85473,
                0xf9651812f2d98c2108410de7440100061ffb72dd3c85cf5e]))
              (.leaf 3383 (packHex 0 [
                0x20,
                0x38088c5c7cf1f596b80003ec20100031716dc9a1c6d24be])))
            (.node
              (.leaf 3384 (packHex 0 [
                0x3000000000002062c922933569c7a7f96,
                0xfebb184210821c2f880435ef44bf451e99273060018c0035,
                0x34502000d488aad2fa12437e41030005ef57318f38e6f2ea]))
              (.leaf 3385 0x100024a658e741a3cb5b2))))
        (.node
          (.node
            (.node
              (.leaf 3386 (packHex 0 [
                0x10000000000377ec2274862ae,
                0x33d12d80544491b1c0a28c4ac482020fd99964b8897306c0]))
              (.leaf 3387 (packHex 0 [
                0x8000000000001d,
                0x93dc9a7666d39bb18e07ce2442bd8221b8100d3da2c87d7,
                0x4f13fd3cdb004e800e398c080043aa2fca3cc160da680002,
                0xf4304000bf03e4864525ae618084001beb63ef3ef46e8bbc])))
            (.node
              (.leaf 3388 (packHex 0 [
                0x4e8dc78c3000da5236e9002a80082,
                0xc602000dc9a1a41bc64a0c84102000260392d7b0676ad6e]))
              (.leaf 3389 0x1001452749a1371097042)))
          (.node
            (.node
              (.leaf 3390 (packHex 0 [
                0x30000000000032a6d2f187ab41bdbe3d3,
                0x45f31a62530291ce88043f3cd962d1521dcf981001ac003c,
                0xa85020021d67b9031a9888f9c1030004662ecbe7112848a2]))
              (.leaf 3391 (packHex 0 [
                0x18ef6a,
                0xeb229d7677f2416016e00498c301000f48d2fbce19ebd37c])))
            (.node
              (.leaf 3392 (packHex 0 [
                0x400000,
                0xb5447f9ac5ee68c23108358551d82b64352e389040,
                0x6e1171bc896104708c00029e204000ff90ae02b3a513e90]))
              (.leaf 3393 (packHex 0 [
                0x1c000000000005db95128ca2f8a6bb4062b13c4104b60,
                0x35042203000000000000002d2e3bdc48991728c9a8518161,
                0x6d691828d0c433ae79a4cff99d70067000e1c142003083,
                0x6ca34cb6ed8bc30000e88810001c8fd4b8092d8e68e80000,
                0xf0308003c31d16ea6cc4480780870006668c732058ac202e])))))))

/-- Kernel-checked Algorithm 1 certificate for `3330 ≤ b ≤ 3393`. -/
theorem certChunk_052_ok : ∃ node : CertNode, verifyNode node 3330 3393 = true :=
  ⟨certChunk_052, by decide⟩

private def certChunk_053 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 3394 (packHex 0 [
                0x30000000000069372f30a7183d58768b9,
                0x70c11d02a80335a489040bb40026b7d9df0085b001d40046,
                0x5850200306012cc73112d51501030002269165a6b1d17ca4]))
              (.leaf 3395 (packHex 0 [
                0xc00000000000279,
                0xd0c3cb8cf2c5d4f27747c62a035e8301ad90140000000000,
                0x1cff025524789a8ffe8289c0c1803fe48c101d892b61f,
                0xf8969ef803802b80054d8a0c0001b8b8011deee550780003,
                0x84306001d023e5472ace0b908106000530564a14121a59e0])))
            (.node
              (.leaf 3396 (packHex 0 [
                0x100000000000000021bf48,
                0x60c66893c57d33022800915c3010002136cc7613ab257aa]))
              (.leaf 3397 0x10018cf029af7bdd2c84c)))
          (.node
            (.node
              (.leaf 3398 (packHex 0 [
                0x142e03,
                0x2d791b2a783941c01560041b03010002d7e1db93b509d1fa]))
              (.leaf 3399 (packHex 0 [
                0x800000000001cbadf110a0b7a7a466,
                0x1427e8638c521060e90900c0000000000000005249a8fa88,
                0x1068e2d25dc07d801f208c08007c632700483434d8080004,
                0xfc404000e9adeef43c5afb02c08400033635c9a77255b3c2])))
            (.node
              (.leaf 3400 (packHex 0 [
                0xa0000000000004,
                0xf126f8461459f2ed18ebb1a1e021f0163c11012f5d8441c3,
                0xfe28203c8800630014f28c0c0100f9180d8a26d519c80009,
                0xdc406003f028ce722a1d2a434105000272c5e03312689c98]))
              (.leaf 3401 (packHex 0 [
                0x800000000000204de1184135,
                0x2dc77e6de77189c0c320a2f924010002578b243b76a52f72])))))
        (.node
          (.node
            (.node
              (.leaf 3402 (packHex 0 [
                0x5000000000049958a3,
                0x44ebcff27fbd016975f2583c9c5cce449080000000000000,
                0x124a0fd8fc71821da36fc6e1281128072640e0c0ee9c2e6c,
                0xabf1bbcef400268004678a0802bbc7d151d77697fb380001,
                0x583040032bdfdab9fce313c3c085000ff7b093f9e8a3c3d6]))
              (.leaf 3403 (packHex 0 [
                0x80000000000011,
                0x8b4c27b4f8be21398008d722602ec825ff8900fa4550980d,
                0xa953834d2c8052800f6c0c0800bd45473637b3c92e280003,
                0x20304001607efc21426801ba80840005d8ea7612bd2c5f18])))
            (.node
              (.leaf 3404 (packHex 0 [
                0x235188,
                0x9ca1d6863e678c401580042283020004e0cfdf8402629b12]))
              (.leaf 3405 (packHex 0 [
                0x60,
                0x1c4cf7ea64558b6a4a000062a205003dea83f29dfea56692]))))
          (.node
            (.node
              (.leaf 3406 0x3e945f3651d376986e)
              (.leaf 3407 (packHex 0 [
                0x1000000000000000c78c7a,
                0x33b0e066eace0f502ba00d6fc301000b59b2e877fc7fee12])))
            (.node
              (.leaf 3408 (packHex 0 [
                0x6000000000000013281639bf70187,
                0x68997ec61140fa0061e00e08002fc7026af40ef4a728000a,
                0xb84040005cf3dfa2f296538b40830002cb51852bd369c032]))
              (.leaf 3409 0x442faef96ea0cc5e0)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 3410 (packHex 0 [
                0x600000000000003ebf64ef97eaf50,
                0x5f7ace4e17c18580ccc88e08012f2dd96b59515f6b680011,
                0x8c4020005bc6629541e458fa4103001507d6b4ec60ce5f2e]))
              (.leaf 3411 (packHex 0 [
                0x8000000000000012ffa99034,
                0x15546c44035f83d03500129d038100032abbc4e329dc07fe])))
            (.node
              (.leaf 3412 0x1000366f2f11171377332)
              (.leaf 3413 (packHex 0 [
                0x242664,
                0x148a69fe2b11da601280033e828200083f8ed8d78a806410]))))
          (.node
            (.node
              (.leaf 3414 (packHex 0 [
                0x101449,
                0x9f31f3445a718ac009800110a28100056488538ae59af2fc]))
              (.leaf 3415 (packHex 0 [
                0x80000000000099cc5d464730,
                0x7169cf7c9fa98d612f21536a44010003c9aa7f462deaa39e])))
            (.node
              (.leaf 3416 (packHex 0 [
                0x3000000000000b44002c5181a8ca27e07,
                0xdc9b1381864145b28804013cd74fb276bddd841401440025,
                0xf05020013d97553dc9c68dc8c1030008aa9e55f51f00c4e6]))
              (.leaf 3417 (packHex 0 [
                0x20,
                0x4177feb432d52f59dc00089c20100047afe7d6cf8a2abda])))))
        (.node
          (.node
            (.node
              (.leaf 3418 0x1000310e687cd042c3562)
              (.leaf 3419 (packHex 0 [
                0xa0000000000002,
                0x2a5a1c0fc84b9a955ab304e1b01d201142d0e10766485713,
                0xb2367bc44e805780111a8c0c003ff30cdd083f3320580008,
                0x78406001d038ec6ec7f61a33010500038467818bd0f81cb6])))
            (.node
              (.leaf 3420 (packHex 0 [
                0xa000000000000e5410e038219fdea3,
                0x97b215e2342a181fdd89010000000000000000871a315726,
                0xdedf0006eac075801bee0c0c010170a2b612a9f2fc48000c,
                0x3c406000c086ed7bc8673cf6410500022a6196a422bcd26c]))
              (.leaf 3421 (packHex 0 [
                0x128b36,
                0x7a8d40ebb76b8b00142003b7830100034c5fa53b15623b74]))))
          (.node
            (.node
              (.leaf 3422 (packHex 0 [
                0x20000000000004b16e74fbc,
                0x656232f4b9af1d4470558041618203800000000000008753,
                0x8c2e0d8b2bfbb3371584103960153843865cd3367ac1e8c2,
                0x970ea013400371830500ebd0adacfff02581a0000478102,
                0x803ddccc77ad5e3d468800005c86140030a81be7c83eb713,
                0xc820a0010705ed186b7ca4a9c0880002d4d430582cf04bbe]))
              (.leaf 3423 (packHex 0 [
                0x500000000011934d88,
                0x5a9c335c6b094e5c9326a3f30637b749080000000000000,
                0x1b2a7a9558b16592d7c630613011c0078e78e0c08531407d,
                0xb7705a9ed100278004978a080050d6d1cbeee23bb7c80001,
                0x64304000337bfa0f830c01d340850012d8bbff9cb556bb04])))
            (.node
              (.leaf 3424 0x10003844f40115c3722aa)
              (.leaf 3425 0x10004f50b6a6ad8796932))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 3426 (packHex 0 [
                0x100000000000000116b2a6,
                0x1e60bc7d0cbd4d030e0103b430100061d0739008b37f332]))
              (.leaf 3427 (packHex 0 [
                0x10000000000000001ded0a,
                0x7fc091865309e45023a00998830100112fd8972592011516])))
            (.node
              (.leaf 3428 (packHex 0 [
                0x250b18,
                0xe2f08ab34585fe80152004080302000a7f85e1085b9cb50e]))
              (.leaf 3429 (packHex 0 [
                0x200000,
                0x17a6e5a60d3a7e794a38b5ec717e20382062a08020,
                0x1b7296b5e46600258800020a182001b3eca1ad260d2e50a]))))
          (.node
            (.node
              (.leaf 3430 (packHex 0 [
                0x80000000000017913529d199,
                0x8c2a1d93699988c0a7207de9040100036c081b9ecb4f4122]))
              (.leaf 3431 (packHex 0 [
                0x170916,
                0x1bd5cea6dbf0096015c0043a030100055273101dd1bc36f6])))
            (.node
              (.leaf 3432 (packHex 0 [
                0xc000000000000fa,
                0x17c5600c5f05b8a01369fe22c29781f11010140000000000,
                0x377c03bc0541679a46a1fc09b802c5e8c10072e74dcd,
                0xb38ad67f1a80248003f58a1004506027f82d34b309300002,
                0xd43060008845cfa8803046ed0106000341e57b78c7c2709a]))
              (.leaf 3433 0x2d560fa5918bed91e))))
        (.node
          (.node
            (.node
              (.leaf 3434 (packHex 0 [
                0xc0000000000000094951b77a0fe21,
                0xee26e9c21040e80056560e10016fbdd7a85fe2dd46780009,
                0xdc40800121bc883704bc93bb40870005bd90176c07f8ed74]))
              (.leaf 3435 (packHex 0 [
                0x4000000000000001be41f4b1866be307534da045c0127,
                0x90602001cb490fdff1bb61898102000458f556739b7d42be])))
            (.node
              (.leaf 3436 0x20e58cac856d2d652)
              (.leaf 3437 (packHex 0 [
                0x8000000000016c6a84ad2d212e8895,
                0x6cdcd12394531862ec9900c000000000000001d3916c9cfd,
                0xa481ae9406c07f001f988c0800513e65e9644d08f2f00005,
                0x8404000331c2ca4a396ab23c08400024a93118d4676b174]))))
          (.node
            (.node
              (.leaf 3438 (packHex 0 [
                0x20,
                0x1d5ccf03662e7f6d840006f220100031412a3b13f0f5a9e]))
              (.leaf 3439 0x9efe078dda3d920b6))
            (.node
              (.leaf 3440 (packHex 0 [
                0x140000,
                0x354a4053d29f0cbd5dd68e11c5386b205f3172020,
                0x162f8a34b67fdea9142e4811e004cfd181,
                0x802c4b0fc18a151cc6bd0001f2080c0018e5f6661ce1f2c7,
                0x88206000c8594f3d5fc38acb40850003d3b5ba319333cbe2]))
              (.leaf 3441 (packHex 0 [
                0x8000000000000117f8ca9931,
                0x335238ca783b85f0614033086381000765b41082a6d00240]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 3442 (packHex 0 [
                0x80000000000011,
                0x826d55b84c7ae41ddc40ade2602f282681b900dc897d5895,
                0xdca541ee7c0053000f920c080057cebe40a206af30f00003,
                0x2430400080cfff3e1d8652e100840003c77e02d1cec78dae]))
              (.leaf 3443 (packHex 0 [
                0xa00000000001544,
                0x432e5c4537fa4c6f5af84236c4df058eda10100000000000,
                0x953e3c90aa8fa455f070740c1003f780c0c04a2ad3c7,
                0x2303d785e2801d8002d48a0c00b4b111dd6779cc17700001,
                0x3060012beb43ce70a239fc408500057803171d7b557e2e])))
            (.node
              (.leaf 3444 (packHex 0 [
                0x200000,
                0x862232cf41532556407748b0d40e380848687020,
                0x41b9b6d16fc7577b58000108182000204a32eda0faa6e1e]))
              (.leaf 3445 0x5000e604ca874df13a45a)))
          (.node
            (.node
              (.leaf 3446 0x309b3ec6fdf69aef2)
              (.leaf 3447 (packHex 0 [
                0x200000,
                0x61bd0e78e5672053c7941770e40fcc09de447020,
                0x1de0ab16238e59c140001201820003e03286386b3c2aa6])))
            (.node
              (.leaf 3448 (packHex 0 [
                0x800000000007cd088bb32b86,
                0xa0fd9ae9888d90a19a4231f16481000eeabff6c8d3ae6cca]))
              (.leaf 3449 0x3893fcf4d7ca11cb0))))
        (.node
          (.node
            (.node
              (.leaf 3450 (packHex 0 [
                0x600000000000008b4a997e54ddb1b,
                0xe295dd8618018a00d0978e0802841328f98902e5d3500011,
                0xc0404001f99187dbf6e612d6010300083dd683262617f1fc]))
              (.leaf 3451 (packHex 0 [
                0x20,
                0xc8d6eeb813fb022180004382010006d332cfb54ee8ff46])))
            (.node
              (.leaf 3452 0x1000711d1cbc0d2927696)
              (.leaf 3453 0x2000bb90d6e82f13b0370)))
          (.node
            (.node
              (.leaf 3454 0x2645362d6c0de0f12)
              (.leaf 3455 (packHex 0 [
                0x1a8848,
                0x51e63dca2c530de0190005506301000209891c41e5d0145a])))
            (.node
              (.leaf 3456 (packHex 0 [
                0x40,
                0x1b03040a00c1dd9ab400009a420300025068305a0c57e15e]))
              (.leaf 3457 0x7912fc8dfd085fe54))))))

/-- Kernel-checked Algorithm 1 certificate for `3394 ≤ b ≤ 3457`. -/
theorem certChunk_053_ok : ∃ node : CertNode, verifyNode node 3394 3457 = true :=
  ⟨certChunk_053, by decide⟩

end Papers.arxiv_2406_06191
