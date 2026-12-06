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
# Algorithm 1 Kernel-Checked Certificate Part 30 (`7170 ≤ b ≤ 7489`)

Kernel-verified (`by decide`, zero `native_decide`) Algorithm 1 range-search certificates for
`7170 ≤ b ≤ 7489`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06191

private def certChunk_112 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 7170 (packHex 0 [
                0x20,
                0x9654eb44270e7ec3f0000b0c201000295d0a4f50434576e]))
              (.leaf 7171 0x2d2ad27f47be408a8))
            (.node
              (.leaf 7172 (packHex 0 [
                0x17dda4,
                0x53e421c6662087a01680047c22810003155ab058564abdf2]))
              (.leaf 7173 0x200029fcfcffb71d39f5e)))
          (.node
            (.node
              (.leaf 7174 0x689b243a1b4639934)
              (.leaf 7175 (packHex 0 [
                0x400000000000000b15ab9518b1278ca12bc860698024e,
                0x306020039b997b44b1f43b2701020005313406d4a95253f0])))
            (.node
              (.leaf 7176 (packHex 0 [
                0x4edaebc97584a98ab4ed402ec0098,
                0xc0502000464bb6e7e1adee2e410200035b08e457f772a4fa]))
              (.leaf 7177 0x34149d82f529e76b4))))
        (.node
          (.node
            (.node
              (.leaf 7178 (packHex 0 [
                0x800000000000000561abc63e0d1b5aac6d4b6058001b3,
                0xe4604001c7cc5e67d6a18585410500020019d4a14b755242]))
              (.leaf 7179 0x2e7864224a26ed0b4))
            (.node
              (.leaf 7180 (packHex 0 [
                0x20,
                0xe0a4f2dd99e00c29dc000efa2010003ee9ad9c311c83266]))
              (.leaf 7181 (packHex 0 [
                0x400,
                0x380e8ec5ff4a78bd1c41dae0a3404c3b06020,
                0x518178896be19c51d00000bc182000bb1a9c34dfb80d640]))))
          (.node
            (.node
              (.leaf 7182 (packHex 0 [
                0x30000000000186d4118e6d029b30504fb,
                0xd2b923237885031ac80433dc0712cae25f33f2140224005a,
                0xd45020010ce851583eeb81234103000c5576df4668e953f2]))
              (.leaf 7183 0x25c05e1297675a6c2))
            (.node
              (.leaf 7184 (packHex 0 [
                0x100000000000000593b537,
                0x97838899db8ea1d045601d1ac301006175a7504cac2ff12e]))
              (.leaf 7185 (packHex 0 [
                0x1000000000000001af8dee,
                0xf0d5493940641ab02c200dae63010003c511c2336312fe52]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 7186 0xfe966c1f46a6b8fc2)
              (.leaf 7187 0x2b230dedac291618a))
            (.node
              (.leaf 7188 (packHex 0 [
                0x10000000000000013ec5c8,
                0x58f2cda9712955103340119c23010002a216034d57f7e4ae]))
              (.leaf 7189 0x100020223859a6bbf5b9a)))
          (.node
            (.node
              (.leaf 7190 (packHex 0 [
                0x1000000000000000109fb0,
                0xdf82eb88886ab4301940056b82810004e60b7054fef88ade]))
              (.leaf 7191 (packHex 0 [
                0xe00000000001241,
                0xea53188f4f533d3161392e38050e05e8f290180000000000,
                0x17fd7e07a6419a742151facc2a829f013faf1c28000000,
                0x110e897ee65020e04777980ae0021c61420014cb,
                0xeae37518062b780001c8881000186bf6919869482b280001,
                0x803080010350d0ade6bc063fc08700092a3ccf877457e802])))
            (.node
              (.leaf 7192 (packHex 0 [
                0x20,
                0x4591053ad6edbcc913c000e522010002c7f6d3887e5d1de6]))
              (.leaf 7193 0x23ade49ae2d796cfe))))
        (.node
          (.node
            (.node
              (.leaf 7194 (packHex 0 [
                0x200000,
                0x7631ff7929927fffc7dae330c40cc006e8fc7020,
                0xcfae59520735a6aa00000e2182000400d8fb65bb60deb6]))
              (.leaf 7195 0x34b5a1a579f2c86e2))
            (.node
              (.leaf 7196 (packHex 0 [
                0x20c6d9,
                0xcbc3ec1a4acb4d200d4001d82283000278f4e4019862d44a]))
              (.leaf 7197 0x1000235d091a2333015b8)))
          (.node
            (.node
              (.leaf 7198 0x5bf30fd46d72fddda)
              (.leaf 7199 0x27ac17fc7608df68a))
            (.node
              (.leaf 7200 (packHex 0 [
                0x80000000000004,
                0x3466f42cfc118c75d70387e1bc1e60127f38e0c3a56381b1,
                0xe6e0f710c0803a8008b60a0800cd33a57a453e0b37000002,
                0xc304000ce6a6f447fba11d2c0840004ec1081dbdadcdb50]))
              (.leaf 7201 0x913472562339ec59c))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 7202 (packHex 0 [
                0x400000,
                0x8c9555eba3b7c36088c358a771a825442942208040,
                0x401686726fbfdc7f3400022a1840005d196e24c45a610a2]))
              (.leaf 7203 (packHex 0 [
                0x1000000000000000447417,
                0x6d538b3dcb49b43029000c1a63010002743df96ac55f3e16])))
            (.node
              (.leaf 7204 0x243c302f9694abcda)
              (.leaf 7205 (packHex 0 [
                0x600000,
                0x39f52be6325c3371ce6dc1a110e13dc0e758c7060,
                0x2aed8288b12762cd000001481860002908c27aeb253d71c]))))
          (.node
            (.node
              (.leaf 7206 (packHex 0 [
                0x20,
                0x487461ca587e47b45a80013602010004d9b4144c416ac8d2]))
              (.leaf 7207 0x2081435ac4db81960))
            (.node
              (.leaf 7208 (packHex 0 [
                0x180000000000,
                0x2f88dce8502014daee516679c4d86090501411c28000000,
                0x389ea8ed53ede7062a905815d006b6518200e999,
                0x47a3b36a6fb601000480080c003d7eac6b480614c4b00003,
                0x43060006c01cfdaba18f4fb010600053c45168ba49d469a]))
              (.leaf 7209 0x74f2fe03301a04332))))
        (.node
          (.node
            (.node
              (.leaf 7210 (packHex 0 [
                0x1d91dd,
                0x5b6dd0054e5e44a01600044a42810008a590edc95d78e90a]))
              (.leaf 7211 0x1705a8ecddae6fe54a))
            (.node
              (.leaf 7212 (packHex 0 [
                0xc00000000000001694a67df8a7,
                0x211fae186d40ee005a430c08028877ca18623363a8680009,
                0xbc404000fcae50e88d9550d6c0830003ee89d801322454aa]))
              (.leaf 7213 (packHex 0 [
                0x200000000000000274ba84,
                0xca2a640f44160901fc007efe3020044d61a2aa1567dd550]))))
          (.node
            (.node
              (.leaf 7214 0x8c69d3a43364f727a)
              (.leaf 7215 (packHex 0 [
                0xc0000000000141c,
                0x61af167e8c4cfb62bbe2d63d45b5873ce990140000000000,
                0x7bd0529fa2a0eda13d45a7c12880821d0c1057b538033,
                0x2051d1c24803c0009228a0c007bbba749ddf8bf35e00005,
                0x203060029ea619b470edc7af41060003333e1430c21f0afa])))
            (.node
              (.leaf 7216 (packHex 0 [
                0x100000000000000076c30f,
                0xa63080591a1cf7f027800b6543010004f78693f02e35c448]))
              (.leaf 7217 0x322d50ccc780bef28)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 7218 (packHex 0 [
                0x200000,
                0x1883aad6bf9205d4909bc350aa0a5c04e3887020,
                0x9372e7ce4fc4da33680000be18200238d240c76186816d2]))
              (.leaf 7219 0xc133d47bea2cc0c1a))
            (.node
              (.leaf 7220 (packHex 0 [
                0xa00000000000083747e91e5ed82c6c,
                0xade2bf6200252019d468e100000000000000009a34a14f69,
                0xd3fe98056dc0690017078a0c044c11d88936b731d538000a,
                0x444060041b16c79f1ad75842c105000534b7d151203f5a5e]))
              (.leaf 7221 (packHex 0 [
                0x24000000000000031720e114ac9,
                0xc36277990fc13100885b0c18012b480aa48e41e9a358000c,
                0xd440c002dc02177b22acb8ffc08b000a81bdabbfe640645e]))))
          (.node
            (.node
              (.leaf 7222 (packHex 0 [
                0x1029ec,
                0x319c71ae3d1e4bc00c00019182810002db0c2ee47afdec3e]))
              (.leaf 7223 (packHex 0 [
                0x140000,
                0x4c12594ae9be38d4fa46e929cc7c0b9b0edf5a2020,
                0xcb083bf9b45c7a0a439fd81b5009c52181,
                0x800781fe6e99f53e09e70003358808000ab2bcdb7f598a65,
                0x30204000b0d5f3f28a44b5a200850005c5c82949587e9f1e])))
            (.node
              (.leaf 7224 (packHex 0 [
                0x2400000000000ab6b3cea556,
                0x7ad11f331271fc61884f08863c204000000000000027077e,
                0x28bffce75fef4a0e785d05f20313de387000000000000000,
                0x6138fd91fa873b260bafb0220008e38306052dbcc29cafa5,
                0xc7201c00c20019ac28500017d69407bbada6682000251102,
                0x800da0a532b6d8dd85c8000035861400defd053065ebb14e,
                0x8020a0027d3e2cb5f5ddc55c8089000374ced2aecbe4f41e]))
              (.leaf 7225 0))))
        (.node
          (.node
            (.node
              (.leaf 7226 (packHex 0 [
                0x100000000000000,
                0xbb265ba2d9d01afd8b2ac0e17417c80c4fe8e1841023c416,
                0xcf125aa7fe803080066b0a14020b0f9f7102d8466b900001,
                0xac30a0018be14dcffca7aedfc0890003a40a7d7cb0f1a3a0]))
              (.leaf 7227 (packHex 0 [
                0xa00000000001dbf441ae58aa2ad296,
                0x8fff2863e05cd877061101000000000000000eab04fdc66f,
                0xb7d259929040da804e2e8c0c0944b57f65a65081ab980019,
                0xac404003cac5b3689502ddef01050005447863e283e05848])))
            (.node
              (.leaf 7228 (packHex 0 [
                0x127b6b,
                0x30c923abd4914bc0140003afe28100021a0a956b1d07ade2]))
              (.leaf 7229 (packHex 0 [
                0xc0,
                0xe4d0060f4d3d7526f400066a20b001213a1ffcd6bf1142c]))))
          (.node
            (.node
              (.leaf 7230 (packHex 0 [
                0xa00000000000231b1fe22e61934c17,
                0x9fbc1d2200252019da80e100000000000000005a83e8ed18,
                0xa5bc8c6ff4406900170c0a0c00822bdceac6a0479b98000a,
                0x444060027dfa1fe1127d5e95c1050002fc37fc745f7cdbb4]))
              (.leaf 7231 (packHex 0 [
                0x800000000002aa7b44204363,
                0xf39cd422759d8cf121a13a8ca401000660c35757c0d44c58])))
            (.node
              (.leaf 7232 (packHex 0 [
                0x6000000000000f3ec4ef27a11bc24,
                0x7ba171b22402b58216e68e0803c7ddee0d7a519968e0001f,
                0xec4020054c0b044e094e6d99008300066398ab0177991df0]))
              (.leaf 7233 0x6d0fccf88e5a02160))))))

/-- Kernel-checked Algorithm 1 certificate for `7170 ≤ b ≤ 7233`. -/
theorem certChunk_112_ok : ∃ node : CertNode, verifyNode node 7170 7233 = true :=
  ⟨certChunk_112, by decide⟩

private def certChunk_113 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 7234 (packHex 0 [
                0x200000,
                0xf8b5cf7656632a60e59418f0ec10680a83447020,
                0x22e111cac593fdd2c4000116182001da172f37841b44a5a]))
              (.leaf 7235 (packHex 0 [
                0xc000000000030aa,
                0x9bb6445422422dd132259e3d45b787413110140000000000,
                0x6209762caa9823ac20ece7c12900825a8c101be3adf17,
                0x77a86dd673803c0009260a0c00721450463bb213df300005,
                0x203060001878146256d3321e810600035da5099722c43108])))
            (.node
              (.leaf 7236 (packHex 0 [
                0x80000000000000f5cb2358e1,
                0x1342fad5761d8640682039302381002e2fb758a1ead36eb8]))
              (.leaf 7237 0x10002d3859543f88be36e)))
          (.node
            (.node
              (.leaf 7238 (packHex 0 [
                0xc00000000000001146f43fef19,
                0xe86b5ca845c0d9804d998c0800275b73e2535f91b7780008,
                0xd0404004f217658efa44d8fb40830002a5f42e7a5b44d300]))
              (.leaf 7239 (packHex 0 [
                0x103fa9,
                0x38cdc0be5539fbe00bc0018802810002a8df29976cc37766])))
            (.node
              (.leaf 7240 (packHex 0 [
                0x200000000000003445c660,
                0x5c4f678ac8ec8c304ac020f0830200042c0ca455944a678e]))
              (.leaf 7241 0x10009a9952451ed0ba31c))))
        (.node
          (.node
            (.node
              (.leaf 7242 (packHex 0 [
                0x180000000000,
                0x4286b1037ddde0dd5c3594d144d860d05064a1c28000000,
                0x89c89cbf0ab835b8785ee815d006bbb18202047b,
                0x1f0e34aa13d401000482880c01a5cd8a91f9712b18080003,
                0x4306000ca8440ae55202f0a81060007c88e94b265078792]))
              (.leaf 7243 0x2350177a5ed41d492))
            (.node
              (.leaf 7244 (packHex 0 [
                0x40,
                0x166deacd27b785ffd00003ea203000234efb6fb0235a91a]))
              (.leaf 7245 (packHex 0 [
                0x600000,
                0x932db083eccc4dbecbb3e5af10e13ec0e86a87060,
                0x5413b1ac6196d2c0f000014818600028bfda5764afd1d3c]))))
          (.node
            (.node
              (.leaf 7246 0x68289e1cbe1d58270)
              (.leaf 7247 0x24bbd3796780fb140))
            (.node
              (.leaf 7248 (packHex 0 [
                0x60000000000011d891615142bd39f,
                0x6d50e32229034682de3a0e0807365c5c455423becae00027,
                0x6c4020002c7b24eca35e52b04103000e0317f794a506c4ae]))
              (.leaf 7249 0x489dc772a0dea3e92)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 7250 (packHex 0 [
                0x2000000000000000289d3c,
                0xf980100a4802a1b01dc00716228200060e33289f62bf126e]))
              (.leaf 7251 0x31837827eac54b7a2))
            (.node
              (.leaf 7252 (packHex 0 [
                0x60000000000023a6f4f5d02121263,
                0xca48ea6e28032882b2b28e0805dab7dccbafdbbd23c80025,
                0xd8402000379c07a49bb709a341030003603f6482b5a6eb56]))
              (.leaf 7253 0x20003256dc0785c957096)))
          (.node
            (.node
              (.leaf 7254 (packHex 0 [
                0x11d219,
                0xc0504426a1b4c96011a002f642810003e09246510c93154e]))
              (.leaf 7255 0x5ac4bd4f3f494a0ac))
            (.node
              (.leaf 7256 (packHex 0 [
                0x80000000000001938ecdce80,
                0x85728e97c462869070004099c38100023bb0bf7f42ab2262]))
              (.leaf 7257 (packHex 0 [
                0x10a9c0,
                0x1556f005b621e20108002aca2810002e557619532ebf208])))))
        (.node
          (.node
            (.node
              (.leaf 7258 0xc352078d2b301908e)
              (.leaf 7259 (packHex 0 [
                0xe00000000001671df53a6a6cba89711f0f8b638451585f7,
                0x41101800000000000010039d0ec3786eb57865f31c2b02a3,
                0x142331c2c3fffea815215e0dc9e500af0021fc142000b1e,
                0x357e355841388e0001ca88100076f266ddb7bdd00ad00001,
                0x803080085a31eb7acf2b34a3c087000f93ebbae15429f2e2])))
            (.node
              (.leaf 7260 (packHex 0 [
                0x400000,
                0x3f868be1f9a4a2d8b7f60270c00c540689407040,
                0x5b9c7864f65e29bd40000dc1840003c904d219bdd09a22]))
              (.leaf 7261 0x1004c43aac606441d441e)))
          (.node
            (.node
              (.leaf 7262 (packHex 0 [
                0x3000000000008b0b0a59aa6c0a76ee1e4,
                0xd32f1d82b703548408048c87363df62e9582642c01d00045,
                0x20502000f3eba5d7b3362f69c10300038707f7bafe148a78]))
              (.leaf 7263 0x2631dfab866d53da8))
            (.node
              (.leaf 7264 0x1000470766b62220aa45e)
              (.leaf 7265 0x1000c20d07d379cf1995e))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 7266 (packHex 0 [
                0x200000,
                0x1940e0128d16715c262efe66f1781fa41f69388020,
                0x19f73a8006598f4280001e2182000284540827629ddbf4]))
              (.leaf 7267 0x5eb009b6b8f157022))
            (.node
              (.leaf 7268 (packHex 0 [
                0x10c973,
                0x57a848aab3b2b1800de00203a28100d1067e4f862b326bcc]))
              (.leaf 7269 0x10009990bd61b86a4e0b0)))
          (.node
            (.node
              (.leaf 7270 0x1b94b881e816aa1738)
              (.leaf 7271 (packHex 0 [
                0x1508b5,
                0xdb0241b6732825e0116002e4c281000343a66eb2345495f6])))
            (.node
              (.leaf 7272 (packHex 0 [
                0x4000000000000000857e44f90abfa72ba1c26038000cd,
                0xbc50200157043f60db2a4056c10200094b19d4c8e9d17924]))
              (.leaf 7273 (packHex 0 [
                0x1045e2,
                0xefb6387d7bc3d8200c200196a2810004b23ed6d8a32d90b8])))))
        (.node
          (.node
            (.node
              (.leaf 7274 0x252f5a73a2139c9e4)
              (.leaf 7275 (packHex 0 [
                0xc000000000000008195fa03bed,
                0x2ef9513879c0d4804aa10c0800198c089049936924380008,
                0x944040002f63538630bc3519c0830006f78032bf4c51158a])))
            (.node
              (.leaf 7276 0x100097135173a0239c026)
              (.leaf 7277 0x20013dc5e86e6a7bd2552)))
          (.node
            (.node
              (.leaf 7278 (packHex 0 [
                0x10a198,
                0xeceba5992ad485800e60021e028100080c5f3a302419a92e]))
              (.leaf 7279 (packHex 0 [
                0x200000,
                0x45a00c269fbb5c52ed9da8b0c40cc806f1547020,
                0x14cfda93fb8f2dc5cc0000e2182004e4396eae179404d88])))
            (.node
              (.leaf 7280 (packHex 0 [
                0x140000,
                0x8841ee1b6515233af04357e164878d26124ffc2020,
                0x4f4d286b71ec250d3d7f5381e300b895181,
                0x80415917fc308a3987840003a20808005c473dd21b666c3c,
                0xa8204000c6278f755426e37f80850005f4c072a6f1c977e2]))
              (.leaf 7281 0x34fffb39fd3d4332c)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 7282 (packHex 0 [
                0x800000000001bc089b5900f805a87b,
                0x5bb71e23784fb85c4e2900c000000000000000c0681fadca,
                0x1fa3b1ffb64078801d130c08006c5d4ae8a960cad6100004,
                0x943040007c01e2a6baa49a8800840003af95a3b8f7910aee]))
              (.leaf 7283 (packHex 0 [
                0x80000000000515fc1710ef79,
                0xd6f83d5a445f902188820a0664010036650c8019e124307a])))
            (.node
              (.leaf 7284 0x234b6544cc780a94e)
              (.leaf 7285 0x2000451be92a310ddd3be)))
          (.node
            (.node
              (.leaf 7286 0xd830fed8fa414976ce)
              (.leaf 7287 (packHex 0 [
                0xc00000000000001e62f4d20fd1,
                0x5e36afecd0412900825f0c080023f00e5ade19b91dc8000c,
                0x70404004f44a4acbf87b210740830005006e0ca2b92f0006])))
            (.node
              (.leaf 7288 0x2329da6403bc187e2)
              (.leaf 7289 (packHex 0 [
                0x200000,
                0x2e109a9a2f1d5db852263d3113a187414757c7020,
                0x2f9dc5fabec06f9b4000186182000ff495e801b9a49332])))))
        (.node
          (.node
            (.node
              (.leaf 7290 (packHex 0 [
                0x13ca44,
                0xb5968bbeb91b612011e003092281000343da5b34bc59483a]))
              (.leaf 7291 0x2cff6c56c179a56ac))
            (.node
              (.leaf 7292 0x10021ca05eb605c41d49e)
              (.leaf 7293 (packHex 0 [
                0xc0000000000000010493335067627d6349f7204980143,
                0x74608006a0ddf59bca75f2a0c108000462eb1925b20d9ec8]))))
          (.node
            (.node
              (.leaf 7294 0x252693667d9764b2a)
              (.leaf 7295 (packHex 0 [
                0x10587d,
                0x69da0e4099748fc00f000246c28100066b2cfd302c338d14])))
            (.node
              (.leaf 7296 (packHex 0 [
                0xc00000000000293,
                0xb63571f31f5aaee18d73c62d83c783a3e110140000000000,
                0xa383c7aafef5ae8dfac5c40d280495b0c104d515bb1b,
                0x2e7a5e0fec802d8005c60a0c01070759f31e5781d6f00003,
                0xa030600d53a24f09a218709ec1060003085465709145dc00]))
              (.leaf 7297 0x2e0a19b18d8e2644a))))))

/-- Kernel-checked Algorithm 1 certificate for `7234 ≤ b ≤ 7297`. -/
theorem certChunk_113_ok : ∃ node : CertNode, verifyNode node 7234 7297 = true :=
  ⟨certChunk_113, by decide⟩

private def certChunk_114 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 7298 (packHex 0 [
                0xc000000000000038e9172dc69e,
                0xa3181b28b5c14e009e958c0800196e0c7f1b11a99ed8000e,
                0x2c4040019bcf989b8da7e5a40083001785048cba393056cc]))
              (.leaf 7299 (packHex 0 [
                0x800000000000053997cd3c1a,
                0x3f1f7ed4593587207d404dcb638100076a7761c512b4e4be])))
            (.node
              (.leaf 7300 (packHex 0 [
                0x6000000000002e573ee9fb0e775d0c07c,
                0x562b17a1fc41f9cec8081ecd0dbf880c4848fb0c01780030,
                0xc8506002abd012e8cd1a06b9c10600022b9b31694efcdaf2]))
              (.leaf 7301 (packHex 0 [
                0x20,
                0x247fdbbe75f5745c7800034c1810005e4a9015c0452d832]))))
          (.node
            (.node
              (.leaf 7302 0x342d13825c28efc92)
              (.leaf 7303 0x25251cce4305a465a))
            (.node
              (.leaf 7304 (packHex 0 [
                0x30000000000212c1a10bdc4f6bef85f67,
                0x47051ac25f42a88548040ee5ab6fcc823e09800401a8003b,
                0x74502000a7859216eafa2be9c103000590d87dd06cb6d64a]))
              (.leaf 7305 0x9f299b21fc5de57b2))))
        (.node
          (.node
            (.node
              (.leaf 7306 0x100026a789965d2b2fcfc)
              (.leaf 7307 0xa22b62cc03940dc72))
            (.node
              (.leaf 7308 (packHex 0 [
                0xa00000000001834ccd3e4187713221,
                0x485b11239453606381a901000000000000000b3a799665f1,
                0xd5599206bec0c88043b88c0c03da675c6abc0a3b3fd80017,
                0x84040014c29dfe7156994e6c105000e7f56402812e0599e]))
              (.leaf 7309 0x3eb746f3805029da5a)))
          (.node
            (.node
              (.leaf 7310 (packHex 0 [
                0x2000000000005c8abdc930658384f5691f7e7c6,
                0x8091809e7ed203800000000000015e06d670b7a58ef4596c,
                0xd585a05a802d54238600000000000000037771126e5bd615,
                0x3a94df01c20067b4285010f9c968f05f1030aea00076a102,
                0x7fa4e27de9ce0df18000087861000039b85c3eae9f64e,
                0x482080019f08028762ade3fa00880002134b79bd99b37b6a]))
              (.leaf 7311 (packHex 0 [
                0x80000000000001,
                0xe2f2f58e18f1ed3460bd1521bc1e30125128e0cf2042889e,
                0xc36174f1d4003a0008a48a0800485db1f9cfed7ef9e00002,
                0x83040011d1cb0b4937d16d58084000d727e9289eae623e2])))
            (.node
              (.leaf 7312 0x208a9b51a10fc0b9e)
              (.leaf 7313 (packHex 0 [
                0x80000000000597c2d9b428d5,
                0x138eeca55d2d8ed15d81ae2de4010007aaeaeef5a2504052]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 7314 (packHex 0 [
                0x200000,
                0x71d1e6581761f76eaf81a430e40fac09bd0c7020,
                0x156cdb6540702b596000010c1820011d62fdfb0e2a1c4dc]))
              (.leaf 7315 (packHex 0 [
                0xa000000000000690d9e322cabb4047,
                0x4fa04b621827801ca8f8e100000000000000013380b9214f,
                0x51a2e47aba406e0019048a0c01791e65d08fe8362990000a,
                0xe84060006deafb15876b993c41050005d9b8c9b259d5c824])))
            (.node
              (.leaf 7316 0x8c35d0e2c248d9cea)
              (.leaf 7317 (packHex 0 [
                0x20,
                0x16a636379cb55303dc0003d6201000231136855f9895d72]))))
          (.node
            (.node
              (.leaf 7318 0x7df1737826447cf76de)
              (.leaf 7319 (packHex 0 [
                0x400000000000000885e240e8c0a2e11d9d73a06cc026b,
                0xf06020006b1bacb7630a280681020005a2cbf073c6d2b732])))
            (.node
              (.leaf 7320 (packHex 0 [
                0x800000000000a2f834cb2161a6215b,
                0xe74203a348498850b23900c0000000000000009173981443,
                0x16b3ac9b4dc071801a478a0800b78e87b9d46efc04980004,
                0x4430400084ed4ebc295f71b6808400044083a23e1fd751ce]))
              (.leaf 7321 0x26755aa9e6e9454e4))))
        (.node
          (.node
            (.node
              (.leaf 7322 (packHex 0 [
                0x200000,
                0x555131baf9e6cb4d5957195bf322e36d44e87e88020,
                0x2adba2cecb3524c440002fc182000c5619c9abe393384a]))
              (.leaf 7323 0x34e36f3fb870a3262))
            (.node
              (.leaf 7324 0x1b0f9599de638409b6)
              (.leaf 7325 (packHex 0 [
                0x800000000000000050ad1d532a378cdd3fa2202e40096,
                0x1c506002230f1b64dd0fb96f010500028c3e6515bce8da22]))))
          (.node
            (.node
              (.leaf 7326 (packHex 0 [
                0x20,
                0x33ba0186f798d7ab9600012062010002bec03f687d333eee]))
              (.leaf 7327 (packHex 0 [
                0x800000000002df6765a20335,
                0xac4b058159d58ce11f0135d4e401000229425eedb677705e])))
            (.node
              (.leaf 7328 (packHex 0 [
                0x400000,
                0x92d004689739612900607db90f2112c0b589c7040,
                0x3c701a74b2c4ad3cb000012218400032c3c989eeee2a0b6]))
              (.leaf 7329 0x27d079f6d5ae3bc750))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 7330 (packHex 0 [
                0x600000000000ed5ae94b2dd133cb2ca48,
                0xb71186215c224f4480876f6f387e433e2962e4401840033,
                0x84506002f24707e2b3684237410600047a99e8d144054bca]))
              (.leaf 7331 (packHex 0 [
                0x200000,
                0x6767b1209e988f547a1d986af1a0247427c5c48020,
                0x17e56ca51e9b566b5000021e18200b45da88941a9c9015a])))
            (.node
              (.leaf 7332 (packHex 0 [
                0x300000000000e9fe3191cfd5939bb9890,
                0x6f971ee2e243ae7a88049b1b376ed786e30ef93c01e40049,
                0xdc5020007fa19a4f23c3219d01030005706c2be7a0e1324a]))
              (.leaf 7333 0x10002d0bac104dfa9bf96)))
          (.node
            (.node
              (.leaf 7334 (packHex 0 [
                0x20,
                0x1f182849d49b238ee40004382010002df62a2c387a2d1a2]))
              (.leaf 7335 (packHex 0 [
                0xc00000000000000aeb658cb0a2,
                0x2d6298bd96c0cb8045680c08004ce587b0eacca6aa880008,
                0x2c404000de8d6d0857f75dfac0830002400267c3e207f144])))
            (.node
              (.leaf 7336 (packHex 0 [
                0x800000000000008022117c6b,
                0xe451ec49db97857056802a03c381000353d3da9eb39390be]))
              (.leaf 7337 (packHex 0 [
                0x20,
                0x261f43f425e03116080007b42010011d5d9f77656d43c6e])))))
        (.node
          (.node
            (.node
              (.leaf 7338 0xad67bac41959a5d1a)
              (.leaf 7339 (packHex 0 [
                0x80000000000096f11c839aaae9ba0a,
                0x90b2c1237c50285d261900c000000000000001133e999ed7,
                0xe4d9d4750ac079001d438c08002b887af4b6124353080004,
                0x98304000489e25403a715a93808400022123095e2aaa085e])))
            (.node
              (.leaf 7340 (packHex 0 [
                0x1000000000000051fef3621b6,
                0xc26cb17a909887b08be05d83c382000307e7b9f0372bd15a]))
              (.leaf 7341 0x10015fdfc1b4b14130654)))
          (.node
            (.node
              (.leaf 7342 0x5783692873de9aec2)
              (.leaf 7343 (packHex 0 [
                0x20,
                0x2ae9984f3efe5fe0d40007562010088296d155a36ec6d3a])))
            (.node
              (.leaf 7344 (packHex 0 [
                0x20,
                0x2b21a79fa3b8caaec00008da201000473c23ec216fe8cb2]))
              (.leaf 7345 0x1000267fb72284df88382)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 7346 (packHex 0 [
                0x8000000000000257df992ad7,
                0xc99cf50e5de86906fe0407a63810006d4db63ab93b63732]))
              (.leaf 7347 (packHex 0 [
                0xc000000000000020944de040fd,
                0x25d85cc660c107006a500c08023e7e4776fe7ff7fcc8000a,
                0xdc404000f4d750e8b42d9748c08300036124f7ea54e7c696])))
            (.node
              (.leaf 7348 0x21f833716894833e2)
              (.leaf 7349 0x10003aa2640142ea3c5ae)))
          (.node
            (.node
              (.leaf 7350 (packHex 0 [
                0xa000000000008e6297fff13ed38a26,
                0xa097e3a2e43d983c0b31010000000000000008285b63688b,
                0x772554765b409d002d330c0c00b51c1c14161da413c00011,
                0x406001ea89235c36413f0b41050091d21e71a36d85a432]))
              (.leaf 7351 0x23aa11028e55e9ca6))
            (.node
              (.leaf 7352 (packHex 0 [
                0x10be3c,
                0xff2bae0b7fced8600e000207028100037427ee640497baf8]))
              (.leaf 7353 (packHex 0 [
                0x1c00000000000ef03db6474f98f4a3af2b83445,
                0xa877f072e422030000000000000101fc3e8a2613bdd2fb42,
                0xba820700d06e1829ef189519d8bc1a23b71008c0017a2142,
                0x612380fd8a0efd3c800015688100066b750e205a0295c,
                0xb0208000e4131a7c669079a74087000260071635b002a32c])))))
        (.node
          (.node
            (.node
              (.leaf 7354 0x3d4a92b40be7156c6)
              (.leaf 7355 (packHex 0 [
                0x200000,
                0x7b453291033b5fd46e50e4cf14a1a501718f47020,
                0x175bd04f417425328c00019e182000376f844bb0905a29e])))
            (.node
              (.leaf 7356 (packHex 0 [
                0x4000000000000000502731934798ae62e475a03e800f7,
                0xa4602001ea80a94319c533f7810200028c5f0a49977f800c]))
              (.leaf 7357 0x10007f4474c02f05edca2)))
          (.node
            (.node
              (.leaf 7358 (packHex 0 [
                0x200000,
                0xb0d806b3d95bbbe893d381f0d80e800890c47020,
                0x47b9b590bf26197e00000fc1820009bcc3da9e8c501f90]))
              (.leaf 7359 (packHex 0 [
                0xa0000000000020647dc48a8651e721,
                0x3c2a3fa33447804d096901000000000000000d0a97c3f046,
                0x37dbe43157c0b100372b0c0c022d0ea532ee4a4160b00013,
                0xc04060006a73454ba84d642dc10500025b7333b75023908a])))
            (.node
              (.leaf 7360 (packHex 0 [
                0x21aa61,
                0xdb0d25d2baa66c600c4001a2428300028f9d5d5efac0fe3e]))
              (.leaf 7361 (packHex 0 [
                0x80000000000050a08be61101,
                0x7bc2e34ccc8d8b00e6c0d760e381000290f9c6ded96dc9ee])))))))

/-- Kernel-checked Algorithm 1 certificate for `7298 ≤ b ≤ 7361`. -/
theorem certChunk_114_ok : ∃ node : CertNode, verifyNode node 7298 7361 = true :=
  ⟨certChunk_114, by decide⟩

private def certChunk_115 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 7362 (packHex 0 [
                0x200000,
                0x6c6765fe7b3ddb8d4242b7111521b4c1891787020,
                0x8ae87a97645d419b80001aa18200085ec531420b3e1a8a]))
              (.leaf 7363 0x215520b91de4cbef0))
            (.node
              (.leaf 7364 (packHex 0 [
                0x8000000000000099d7ead4c2,
                0x787a92571c1a857056c02a3523810002becc3305470651da]))
              (.leaf 7365 (packHex 0 [
                0x18000000000000cbc33861ddd,
                0x97c7cc7e672e87f09280651fa3830002523d757692774026]))))
          (.node
            (.node
              (.leaf 7366 0x260060a406ca0265a)
              (.leaf 7367 (packHex 0 [
                0x200000,
                0x40b21ff9da9c20c00539d576ab1de2c2c36c8c88020,
                0x22fbbf6ca308b4e4c00027c18200034e9feaa7e453e488])))
            (.node
              (.leaf 7368 (packHex 0 [
                0x200000,
                0x1dc4f26b1fbe836a443c807cf17e2034205b648020,
                0x11ff7445ed15f835ec0001ea182003975d0cea0f1d3a068]))
              (.leaf 7369 0xc7c5ea6978c3f9cb2))))
        (.node
          (.node
            (.node
              (.leaf 7370 (packHex 0 [
                0x4000000000000000365497acf44b927e7143a038000cc,
                0xec5020007536d9a5a30b78fb01020003427a0142ae739f2a]))
              (.leaf 7371 (packHex 0 [
                0x200000,
                0x13bf179545c51582cf6ac7f10320e3288448dc48020,
                0x1cf52a875dc4b9b98c0002c81820003601680cefe902706])))
            (.node
              (.leaf 7372 0x1000d6d181c26c38dbcd2)
              (.leaf 7373 0x40003d375adefa3afb572)))
          (.node
            (.node
              (.leaf 7374 (packHex 0 [
                0x40000000000000006bc37f6b2f23e765ae64a0490013f,
                0xf86020004cac392ad54d66d3c10200131d5674a95e669d66]))
              (.leaf 7375 (packHex 0 [
                0x30000000000013d1401d5b073f43e0a26,
                0x48431661d881c03a08041e1890bdb005f17f15740168002c,
                0xfc50200074ae1f5233fecca8410300044ca0286fd03b41d6])))
            (.node
              (.leaf 7376 (packHex 0 [
                0x10000000000000003b5491,
                0x51423f5529c194d01e60075f4301000393576a12215dd600]))
              (.leaf 7377 0x43847ddf51ca769d0)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 7378 (packHex 0 [
                0xc000000000000002b6c1dd43f4,
                0x61b485286240cb80455a0c0800cfadf7fda69ba8aa980008,
                0x2840400142f3024aa8cfadcf8083000262a491d44ef29540]))
              (.leaf 7379 0x20effb8f2f8902d96))
            (.node
              (.leaf 7380 (packHex 0 [
                0x80000000000028,
                0x24fa53750df912a365444ae29835482f3048e0c7341183be,
                0x6234e3500400590011910a08003de523219a8f8f6f600003,
                0x44304000c649558b5c97dd18808400175246bd028d79e046]))
              (.leaf 7381 (packHex 0 [
                0x800000000000064fc70d5075,
                0x52c3e80ecb8b88d0a9208056638100051a8c9f5fb9b84d1e]))))
          (.node
            (.node
              (.leaf 7382 0x25533ad58e6c4dd6e)
              (.leaf 7383 (packHex 0 [
                0x600000000000005c51697ccc6960d,
                0x6000d3c61a81c8010a110e0800c390a33690976258000014,
                0x44040019c12bc738bf949380083001407db4845d2cf2c42])))
            (.node
              (.leaf 7384 (packHex 0 [
                0x100000000000000064805a,
                0x5387f036b66ece502a800cddc301011e36b5e77c711c31fe]))
              (.leaf 7385 (packHex 0 [
                0x100000000000000066c8fc,
                0xb0a20773fada933027600b5cc3010002aac173400a5d2606])))))
        (.node
          (.node
            (.node
              (.leaf 7386 0x207031c83e0dfbee8)
              (.leaf 7387 (packHex 0 [
                0x200000,
                0x9f4932cbd5921350141d1fef0ee10a80ac8107020,
                0xde1a2bc74f35efdd800011a182000599a16815f01bb49e])))
            (.node
              (.leaf 7388 (packHex 0 [
                0x60000000000dec380606f375ab94ca2f4,
                0xe97f25c3d405e766480870b80f9f15982512d5d802480065,
                0x285060030c181c987aa3870d410600c61ec2176439ea8746]))
              (.leaf 7389 0x1000246a08a394d8f7a86)))
          (.node
            (.node
              (.leaf 7390 0x287532d0b644bbd6ee)
              (.leaf 7391 (packHex 0 [
                0x10000000000000002a6a26,
                0x8a65383974bd8f7028400bc003010002dae125f4c7243f32])))
            (.node
              (.leaf 7392 (packHex 0 [
                0x140000000000021ced2bce41ff0ee86,
                0x6b0285e2642f6026cec8e20000000000000000779320ff9c,
                0xb7d27f8bc2407f801fdf0c180113a258fa3e859d35d8000d,
                0x1440c00448582cdba6dcf384410b00039284b3afabe0c652]))
              (.leaf 7393 0x1133582ee33e532e8e))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 7394 (packHex 0 [
                0x140000,
                0x157943e16b6feb354bb99e2d4c47d8bda0f67552020,
                0x3058918f0961c3c86093bd81bc00a0a5181,
                0x8047df46e402d3e5ce39000345880800880b66f92fe19943,
                0x482040005783c3095d767f1fc0850004042c3e61e8ee4ba8]))
              (.leaf 7395 (packHex 0 [
                0x2400000000000a1ce120f451,
                0x7ff3cef29cf6463087708cb60204000000000000040eb49,
                0x420abb0311fd1d55485e060c0329aa387000000000000000,
                0xc0b23d78315aa76876f9f022800919630606de89f7629cc6,
                0xb251f600c4001a2e28500182c47265f2723cdee00025a102,
                0x80086a9fb6ba811f8383000036061400730d805da4eb5ff3,
                0xc020a001bb75fa369ff1e88600890002baa676c19fefd7de])))
            (.node
              (.leaf 7396 0)
              (.leaf 7397 (packHex 0 [
                0x100000000000001,
                0x1289137e9928864ebfdcae17818300ca718e1831276a125,
                0x1b5c0ee112003100068b8a1400aac483155a178a95780001,
                0xb030a0008ac2f93fd161263f008900a2229391af2111af00]))))
          (.node
            (.node
              (.leaf 7398 (packHex 0 [
                0xa000000000017e68a978ff9a64b985,
                0xbf2ef523ec5ed07b4609010000000000000009692d313f5c,
                0x8b525d1968c0de0050580c0c051eb63756dddf351488001a,
                0x2c40600bea104732cb3f00d601050002109c20b5f9f8d762]))
              (.leaf 7399 0xa6114336be536acdc))
            (.node
              (.leaf 7400 (packHex 0 [
                0x1400000000000087b47bffd6dd30c16,
                0x142496e2642f6826d5f0e200000000000000019d8db03455,
                0x268cf2967cc07f801fe38c18005dfb167fca957c3908000d,
                0x1440c00226a21cb2416e1e8a010b000293030e6d84b228de]))
              (.leaf 7401 0x4cc6d754ead0a47c6))))
        (.node
          (.node
            (.node
              (.leaf 7402 0x10002a4d009e3a562db4a)
              (.leaf 7403 (packHex 0 [
                0x10a165,
                0xbb8a21cdd6a6ab800f80026662810021db6c3697ebda6d78])))
            (.node
              (.leaf 7404 (packHex 0 [
                0x85a80950b540480131fe002480065,
                0x44506002a9a92e8a42adcdfb010500024dacf69672bb3994]))
              (.leaf 7405 (packHex 0 [
                0x3000000000000010f33487,
                0x2213110c85c8801046001d90a3030002b840234f9df2b56e]))))
          (.node
            (.node
              (.leaf 7406 (packHex 0 [
                0x200000,
                0x15e4ce0b951e5c61a52f6810b20b340592f47020,
                0x5f39f3b1f0f8c353c0000ca182000317b74956aa28467a]))
              (.leaf 7407 (packHex 0 [
                0x800000000003523c5c197c62,
                0x908bf264a18d8ed15d61ae08e401001e44f2c5f606050b92])))
            (.node
              (.leaf 7408 0x38ad37ab5cc1174f6)
              (.leaf 7409 0x9017d7598f745612a)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 7410 (packHex 0 [
                0xc000000000000085ed734a7e86,
                0x7df8770954c133808a118c0800713aeb33c984d01258000c,
                0xec4040008dd8ac30e58d8c62008300023b56f26cca354f86]))
              (.leaf 7411 0x304bcd38faf0e2ea8))
            (.node
              (.leaf 7412 (packHex 0 [
                0x400000,
                0xbbc352eccfaa676ad804348114e1ab417adf47040,
                0x420aff81480f8feb100001a218400021d2019d5af3b4d44]))
              (.leaf 7413 (packHex 0 [
                0x8000000000010d5b6e92ba5c54715c,
                0xb61dd4239c547065a21900c0000000000000026cdbc251df,
                0xc7b3ffaa7fc07e001f3a0c0800c4b9a1f2309e153bd80004,
                0xcc304004b273990e73ff599d408400387cf5967186a4fa9a]))))
          (.node
            (.node
              (.leaf 7414 0x2a72ea1210dfa928e)
              (.leaf 7415 (packHex 0 [
                0xc000000000000003f30ccebc1f,
                0xd6d0282d2c0ad8035210c08004eeb11c00443583e200006,
                0xd4304000e5273b1b2ccb0496008300044607ac65daf5d200])))
            (.node
              (.leaf 7416 (packHex 0 [
                0x200000,
                0x37666fbc44ba7bbb3e8e3aef71a424d8287b4c8020,
                0x15f6882aa0917faec40002241820009b558d4bf6bc4cb56]))
              (.leaf 7417 0x42b0c44b09dd9077c))))
        (.node
          (.node
            (.node
              (.leaf 7418 (packHex 0 [
                0x20000000000000026a4a29,
                0x308792748f48cf031e010d1a30200023d5beacae17dbe6c]))
              (.leaf 7419 (packHex 0 [
                0x1054a1,
                0xb2f9b1cff38b14a00ca001b4a28100057ce0478ce34b6cce])))
            (.node
              (.leaf 7420 (packHex 0 [
                0x20ce7f,
                0xd28ff16a4aa92ae012e003530282000424b83b5b8e0c142c]))
              (.leaf 7421 0x300105c384b48234321a0)))
          (.node
            (.node
              (.leaf 7422 (packHex 0 [
                0x1a87bf,
                0xcc9bd71837fa754018800523e2810002694c0fc60ea7c686]))
              (.leaf 7423 (packHex 0 [
                0x300000000000210681b99d4c9cb1ef1e3,
                0x969f1a62528290c3c8040b85788cb8e231f5d30401a4003a,
                0x450200211a5af6e154f0893810300064b9c1ab2f6f537b6])))
            (.node
              (.leaf 7424 (packHex 0 [
                0x2000000000000003824c3e,
                0x13cac845ec8bc85045801d36e302000304614cb90595b47a]))
              (.leaf 7425 (packHex 0 [
                0x800000000000cb4e91c785da4f320c,
                0x21fd8f22ec3ea03dc15100c00000000000000098c87c3902,
                0x60169ec41c06480157d8a08008da92dfcad56523d580003,
                0xbc304000783cda58b7f5c469c084000ed96af09e6e7c6306])))))))

/-- Kernel-checked Algorithm 1 certificate for `7362 ≤ b ≤ 7425`. -/
theorem certChunk_115_ok : ∃ node : CertNode, verifyNode node 7362 7425 = true :=
  ⟨certChunk_115, by decide⟩

private def certChunk_116 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 7426 (packHex 0 [
                0x20000000,
                0x5d12e116ec217bf3dba1d88273011d0b18181a399,
                0xd1b17e75f5e55b0005078808000719e6776aa0b4af580001,
                0x68304000bd53985427957c3d808400060da9dcfaa32fe716]))
              (.leaf 7427 (packHex 0 [
                0x114044,
                0x6c649f538c3c6fe0116002eb82810003f2f50c7771e3ffda])))
            (.node
              (.leaf 7428 (packHex 0 [
                0x8000000000000396a374c056,
                0xdc8067d8a34387b08b605d07e381000231d94b72d16b8924]))
              (.leaf 7429 0x10008a73bb6d7e35ec5d0)))
          (.node
            (.node
              (.leaf 7430 (packHex 0 [
                0x1000000000000000e14249,
                0xc385b437be465b02f400f58230100045f80d2a43855b5f2]))
              (.leaf 7431 0x383b2473d3f407a56))
            (.node
              (.leaf 7432 (packHex 0 [
                0x200000,
                0x4227168fd55be0802ac10510de0f180928f07020,
                0x3c9d452ebd55e8d100001041820002883b974a1815e292]))
              (.leaf 7433 0xecabf59217dbba0b98))))
        (.node
          (.node
            (.node
              (.leaf 7434 (packHex 0 [
                0x20,
                0x308c5b0bd8c2f07c740006be20100120c9105f85ef64c0c]))
              (.leaf 7435 0x278d28a66843b135ba))
            (.node
              (.leaf 7436 (packHex 0 [
                0x100000000000002ff030763ef,
                0xe4a740fe393d86906fc04063438200020ed9e57bcd2437f2]))
              (.leaf 7437 (packHex 0 [
                0x600000,
                0x19f81a03bf938ac517326818f1481a0016a7887060,
                0x74e2e10a1edb18a4a40001981860003c09ca6731d9f0536]))))
          (.node
            (.node
              (.leaf 7438 0x586461bcefc26bb02)
              (.leaf 7439 (packHex 0 [
                0x1c00000000000dcfb9ebd81ee0711ea7fdc1f45,
                0xb078c0743c2203000000000000003d3d689c1b4e99e6b9a4,
                0x47820a00d2761829b9e444f554aea7eac40008d0017d1142,
                0x92c8a91f76e90484f000158881000d6d449f29e4bd05a,
                0x6020800d070bba437187b4a9c08700021ec6db2e7e456934])))
            (.node
              (.leaf 7440 (packHex 0 [
                0x80000000000001,
                0x5a4643c0ca70d230a89e65a18819900de228e0c2e46116eb,
                0x70e65a3b2e80330007040a0800204ca533a88ae789d80001,
                0xc43040008d86c13525859a66c084000ac65e83d6f69d0218]))
              (.leaf 7441 0x76a70794fe33c37a8)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 7442 0x1000245f674e05f1efe64)
              (.leaf 7443 (packHex 0 [
                0x60000000000005bb8412e6a9c0335,
                0x1c247a361f8244818e148e080258d64f27f0e1095618001a,
                0x2c4020000e8440bba3e1e6508083000284e6781227c3368c])))
            (.node
              (.leaf 7444 (packHex 0 [
                0x100000000000019890d7f5688,
                0xb680b02635a788f0ad4085a7438200035b5e7824e3c926c6]))
              (.leaf 7445 0x2000380ca781d27982166)))
          (.node
            (.node
              (.leaf 7446 (packHex 0 [
                0x20,
                0x1b69765699aa80d0ac00036a1810002900eb3299b6d0d72]))
              (.leaf 7447 0x2b905893c42043d532))
            (.node
              (.leaf 7448 (packHex 0 [
                0x48654d3bac04029d70f14032000aa,
                0x8c502000e8322ed69de8a24a01020002c9698674dfbcc230]))
              (.leaf 7449 (packHex 0 [
                0x6000000000000280ebb2f31b2e693,
                0xdfddceca1ec22c8172ea0e080255e6b112dbc1840f900018,
                0xf4402000b1fc179a3bb38b784083000420b98a0ae9923dfe])))))
        (.node
          (.node
            (.node
              (.leaf 7450 (packHex 0 [
                0x40,
                0x13d71055351c6333e1c0007bc20300029ed5ceee8afbae2a]))
              (.leaf 7451 0x5e3ce5b8cf8888c90))
            (.node
              (.leaf 7452 (packHex 0 [
                0x200000,
                0x3cd69f4d0852da275d8a7c3e519222ac2497748020,
                0x3fb106f6f090f39344000208182000251aad674bc7f1846]))
              (.leaf 7453 (packHex 0 [
                0xc882a9ab20a49fcff656c02840076,
                0x9050a003cda6aa24e81758e6010800021ca39b368d3bb82a]))))
          (.node
            (.node
              (.leaf 7454 0x76f6d4afedce8ab40)
              (.leaf 7455 (packHex 0 [
                0x20,
                0x822e71cafd594ad562591b822200e2af181,
                0x804a0b1894d7236fe5d200043c080800080509108b9180b6,
                0xa02040006fe28516231dfe120084000312938a82f268488e])))
            (.node
              (.leaf 7456 (packHex 0 [
                0x200000,
                0xba8b1780362fcb03b53c4cf0ec10640a81387020,
                0xe02e36020e56f952c000116182001455b26821acd942d4]))
              (.leaf 7457 0x38c93e4de2ab01d7c))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 7458 (packHex 0 [
                0x400000000000000a0d4c0a5e915608f02d14607c00303,
                0x246020012df8d243694c758a4102000c9a7307c2e197f170]))
              (.leaf 7459 0x3d72ef08d6ea08cfa))
            (.node
              (.leaf 7460 (packHex 0 [
                0x40,
                0x4e2992cae52a80b98000576203000220ba4824adaafa86]))
              (.leaf 7461 (packHex 0 [
                0x10000000000000001e3d19,
                0x69cde2cd72b8b55019600572828100231d23ac0397c4f842]))))
          (.node
            (.node
              (.leaf 7462 (packHex 0 [
                0x11a413,
                0xa2ef3fd796bc78000fe00284628100046871fa04b7467914]))
              (.leaf 7463 (packHex 0 [
                0x100000000000000027cb46,
                0x870f633141e9d3301e800764028100722b81e8db30991cee])))
            (.node
              (.leaf 7464 (packHex 0 [
                0x80000000000000,
                0x89c4eb39914bd504418273618419280d8110e0c12da3dbc6,
                0xfab37fcb800328006de8a080070c3d171ee34f980180001,
                0xbc304000a1dbfcc8bf201a8900840045b0d585eb615b317c]))
              (.leaf 7465 (packHex 0 [
                0x1800000000000008268920cbfb2,
                0x45a0c062f5c15600a4e68c10003f5069027f0c6a2cc8000e,
                0x884080018be755c0fe70693e40870002566a87868a444d2a])))))
        (.node
          (.node
            (.node
              (.leaf 7466 0x100037f0910e7ddcda876)
              (.leaf 7467 (packHex 0 [
                0x30000000000014384d1d1703eff9618aa,
                0x2971701ea81dcabc804203d0ffa853b350889b00170002e,
                0xd4502000d4d6ccd359756b35c1030003ed493a7740cb6e08])))
            (.node
              (.leaf 7468 0x10026ce11c6e3768ba9de)
              (.leaf 7469 (packHex 0 [
                0x30ed58,
                0xb31ae8b1a107d200d2001d642840010e6991cd6276d6146]))))
          (.node
            (.node
              (.leaf 7470 (packHex 0 [
                0xc00000000000000c4bc9243bbf,
                0xd15a77a3f0c0c30040ad0c080061bfd80317adfd2c780007,
                0xc8404000e7a4f1cfe2c69da14083001c8c0df4c4ef43bdb4]))
              (.leaf 7471 (packHex 0 [
                0x10ecb7,
                0x6dd8b3c2b97f1bc00f400256a2810003bc12e8bfee75d976])))
            (.node
              (.leaf 7472 (packHex 0 [
                0x20,
                0xcdd32502f03dac0add8001362201000fe66be0222c24ea86]))
              (.leaf 7473 (packHex 0 [
                0x6000000000000ce62c12095800cd5,
                0xbe5e53621026901b8810e080438994b6346adcb45d8001b,
                0xfc402000dc5941d91691fc728083002f7d63a25af5f80962]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 7474 0x1000e6b1241a641e7655e)
              (.leaf 7475 (packHex 0 [
                0xc0000000000001dce0ed035fae,
                0xeba7819ca8c1460098248c0801bee447fdb4d2265788000d,
                0xc84040012f45505c87cebf464083000632c1682660f8b552])))
            (.node
              (.leaf 7476 (packHex 0 [
                0x102bd7,
                0xd8c94134a33854400b40016b8281000441a30a2ed877327c]))
              (.leaf 7477 0x100022d05f5168fbcafca)))
          (.node
            (.node
              (.leaf 7478 0x50c0405a663469e6e)
              (.leaf 7479 (packHex 0 [
                0x5b470b774be709564582802a40080,
                0x6c5020011e6e475bdf26bff0010200093f16ff49aeb55812])))
            (.node
              (.leaf 7480 (packHex 0 [
                0x400000000000000021819d72f81f3cf4f0da6037c00cc,
                0x6c5020015df027afd693dabd01020003afd7333087f29416]))
              (.leaf 7481 0x100033e8dd806e8e8e39c))))
        (.node
          (.node
            (.node
              (.leaf 7482 (packHex 0 [
                0x200000000000381278abb33a007ac9937163ac6,
                0x9093e0a2dac20380000000000002deb19c140060f91d01e6,
                0xb785b05bc02e65238600000000000000054b61865667bb85,
                0xed4d9701c80069bc28501c88417b8fef744c62e000787102,
                0x9c0e01c1efa9dc9800008906100033ff18fbaff7149b,
                0x82080021bbc4d350e6cb4acc0880004a16c795567e07616]))
              (.leaf 7483 0x5124178b5e12f9a0c))
            (.node
              (.leaf 7484 0x8640a27683fe5d5f6)
              (.leaf 7485 0x2000229ad781df787c446)))
          (.node
            (.node
              (.leaf 7486 0x9c4b5bec753e7a1e8)
              (.leaf 7487 0x33016da3a0fadbb618))
            (.node
              (.leaf 7488 (packHex 0 [
                0xc00000000000044f1d33417d59142,
                0x555de0e1ec22d8173fb0e1018a019866785517e66300019,
                0x408002e60d3d204cb933cd8086000e14dde1d7620ec874]))
              (.leaf 7489 0x9ca33aeb04aad6e34))))))

/-- Kernel-checked Algorithm 1 certificate for `7426 ≤ b ≤ 7489`. -/
theorem certChunk_116_ok : ∃ node : CertNode, verifyNode node 7426 7489 = true :=
  ⟨certChunk_116, by decide⟩

end Papers.arxiv_2406_06191
