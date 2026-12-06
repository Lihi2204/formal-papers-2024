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
# Algorithm 1 Kernel-Checked Certificate Part 33 (`8130 ≤ b ≤ 8449`)

Kernel-verified (`by decide`, zero `native_decide`) Algorithm 1 range-search certificates for
`8130 ≤ b ≤ 8449`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06191

private def certChunk_127 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 8130 (packHex 0 [
                0xe000000000033e2,
                0x74e73fc8bb5d5d0687fc664707060a397710180000000000,
                0x1be1a8dfedccb4b6b9ff038c34037901fdeb1c28000000,
                0x1052b55abc684e620d76580db0031ab142002ece,
                0xbd4ce7a9e17aca00026b081000b63b4134308165e7600001,
                0xe0308000d60a48bc7b53402e808700025346030c4fbdc566]))
              (.leaf 8131 0xd63f3b163b16b4c28))
            (.node
              (.leaf 8132 (packHex 0 [
                0x20,
                0x1e63a47fcb98a593600004562010009ef52c43edab7a776]))
              (.leaf 8133 0x200037d4d59b0e5474b0c)))
          (.node
            (.node
              (.leaf 8134 0x2035885c3c5335e36)
              (.leaf 8135 (packHex 0 [
                0x1000000000000000188970,
                0x38f81ed592744d30224008fe23010003cbc3076635081bb6])))
            (.node
              (.leaf 8136 (packHex 0 [
                0x1c00000000003eb7d24d3e56d4aa98b222f4cc768ae30,
                0xd5f8a2030000000000000114ab666dea04ef150e066182ca,
                0x16254182ca72920cc49825be515700b70024ac142000f39,
                0x62930dcf422afa0001e5881000c50523cb3ce92283500001,
                0x90308004d76fd2bdb3814422c087000c4e3447fb543d2874]))
              (.leaf 8137 0x2e52ba45565fceb6a))))
        (.node
          (.node
            (.node
              (.leaf 8138 (packHex 0 [
                0x40000000000000022461b3e046c40e6c2970a057401ae,
                0x4602004dc7260edb298627f81020019cd80f5542966c3c6]))
              (.leaf 8139 (packHex 0 [
                0x20,
                0x3384e68a5ea0bb15c0004dc20100020b7fdc02b2851132])))
            (.node
              (.leaf 8140 (packHex 0 [
                0x180000000000003e016d3fd0af9,
                0xfdebf93a3fc13b008f8f8c10024c2ae89f7fa296bb28000d,
                0x304080014693a24a29369ce4408700051bb7fa707947382a]))
              (.leaf 8141 0x1000325f2aa2930d13e10)))
          (.node
            (.node
              (.leaf 8142 (packHex 0 [
                0x80000000000023,
                0x3d4cd279a04951f626fced629834f82eb990e0d63c35375f,
                0xc96bed49ff805880115d8a08000b97259c4669b78ee80003,
                0x3830400163a433b53c75f7b040840003404ee982189faa2c]))
              (.leaf 8143 0x13f8428318c67c4a7a))
            (.node
              (.leaf 8144 (packHex 0 [
                0x800000000000009070016096,
                0xb3de63d6078285b05c002e922381000e0e86e103c6cc6a72]))
              (.leaf 8145 (packHex 0 [
                0x1c0000000000071c53a0f2ed7476984e9a2a4c5,
                0xe87f807f4421c300000000000000c4a9225a17f212fe6219,
                0x3b822300e2fa1829de5f1711903a1d9ee0b009200194d142,
                0x2889c66cbc4db1cb81000168881000180ce736cdbc4cc2,
                0x80208001a828c17b2feffbafc0870087d3dfa23b645921ea]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 8146 0x1002861d87c428703815e)
              (.leaf 8147 0x3b3e4db01cba2a0fe))
            (.node
              (.leaf 8148 (packHex 0 [
                0x4000000000000014b60b5571d77ed9f6adf2607e8031e,
                0x3860200756ddfd94e39d11d601020002940dcdbb2b59200a]))
              (.leaf 8149 (packHex 0 [
                0x1800000000003ed43c52dbe44,
                0x2aa281ce41390e1a2c24585240300104545412a7cea09dc]))))
          (.node
            (.node
              (.leaf 8150 (packHex 0 [
                0xc00000000000001126b4f07fce,
                0x3945f2749240f1005bf90c080322ec35a6da28bc65600009,
                0xcc4040008b17be1a9850dc1c40830002285b94df3f7583b0]))
              (.leaf 8151 (packHex 0 [
                0x60000000000000c19caef38c743bf,
                0xe578cd6e1c01ec012e128e08029e270740c33fe50b380015,
                0xa840200073bf84956b3e6d644083000210fe10d44435b852])))
            (.node
              (.leaf 8152 0xce5e93ba25841bfac)
              (.leaf 8153 (packHex 0 [
                0x1035ac,
                0x21f69e51f2f19b000fc0027962810004bc109a83a0033e9a])))))
        (.node
          (.node
            (.node
              (.leaf 8154 (packHex 0 [
                0x40000000000000177404af0f842a7afad3ece06dc0277,
                0x146020013dd4f149fe182742c1020003b885df199f0b8b9c]))
              (.leaf 8155 (packHex 0 [
                0x80000000000006e0c036cce4,
                0xc00a299a5cc87f091c0642243810002487cfe3a5263f35e])))
            (.node
              (.leaf 8156 0x2e5452c67f09fb0aa)
              (.leaf 8157 0x20005a15c2875a51df71c)))
          (.node
            (.node
              (.leaf 8158 0x24ce9f613c187fe5e)
              (.leaf 8159 (packHex 0 [
                0x100000000000000187d835,
                0x102dc3f298ec0ef030e0103a03010002f7f2d5da0d61fbd8])))
            (.node
              (.leaf 8160 (packHex 0 [
                0x1c0000000000015e6f40285dc6e0936be6c67c4,
                0x705550412941c300000000000000189c3de7c87e60594a1c,
                0xc48183007fdf1828983dd2280893925a1a7006e000fae142,
                0xaf861be097236cf7b0000f606100032eca96f38efa346,
                0x582080016f55325223859d8bc08700057aa48bf13ed568f8]))
              (.leaf 8161 0x6a91b27f0aeacc48e))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 8162 (packHex 0 [
                0x300000000000342c6e187a2f006597a5b,
                0x531717e2048207b608040963c5f49f931af7440c017c0031,
                0x6050200f55cd3d4820dcad9441030004792f8a52811dce16]))
              (.leaf 8163 (packHex 0 [
                0x80000000000146426e34795d,
                0x6a341bd800b68d71306155ac040100023b2dfa739f76e854])))
            (.node
              (.leaf 8164 (packHex 0 [
                0x1000000000000000a61b71,
                0x938a92b2a7dd92903260110c0301000733504af060e79598]))
              (.leaf 8165 (packHex 0 [
                0x80000000000051,
                0x6653837e86a1241b62a323e21c27b81ce820e0d0b5a7c233,
                0x1f2d205d040047000c1d0a08002921a5464b1b5bfb880002,
                0x88304000dd3bcb01e946b138408400216676493bc227a6c6]))))
          (.node
            (.node
              (.leaf 8166 0x33e63d2b2aa529e84)
              (.leaf 8167 0x269cbd41819865284))
            (.node
              (.leaf 8168 (packHex 0 [
                0x2095b3,
                0x736fabbaba9839800bc00183828300021972cc75629d727c]))
              (.leaf 8169 0x9fbdd53f742e252d0))))
        (.node
          (.node
            (.node
              (.leaf 8170 (packHex 0 [
                0x20,
                0xbaa9ed5ba8ade80673800156620101720b5f3b5b8261338e]))
              (.leaf 8171 0x2fd16fa2a2de78a80))
            (.node
              (.leaf 8172 (packHex 0 [
                0x1000000000008ecf99bf03453070157,
                0x960d3ee4707068a3a3c10180000000000000024ded156d30,
                0xd65e1523b2c09b802c740c1001c21d418ea8889970e80006,
                0x8308001bcb03266a8b474da40880008367f7a65f66301ae]))
              (.leaf 8173 0x200038b47dc6fbf932b02)))
          (.node
            (.node
              (.leaf 8174 (packHex 0 [
                0x8000000000001e728addc18c,
                0xf01b38a53c78ba0f820f332a3810160add2bc1da4e97462]))
              (.leaf 8175 (packHex 0 [
                0x4000000000000000c3a0a3821d5f2f302c8ba04a00147,
                0xd860200037090049b3d936bfc1020003a3570a17b69010f8])))
            (.node
              (.leaf 8176 (packHex 0 [
                0x8000000000002cc5d2911405,
                0x7e63d10bbf698b30ec80e05c2381000297c5f0c4b9a86eaa]))
              (.leaf 8177 (packHex 0 [
                0x20000000000000094222db,
                0xf8ba665743e2fff042c01b4c23020002d13fe5a532fd0110]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 8178 (packHex 0 [
                0x20,
                0x198d5a5b80fb6ee31a0000ed42010002323457e7d28e706a]))
              (.leaf 8179 0x22d9dcc32dc031532))
            (.node
              (.leaf 8180 (packHex 0 [
                0x400000000000000154994cc0095a4d9dc0b2204480120,
                0x4c602000130bab2d1eb0238581020011bc1eae9b92e421e6]))
              (.leaf 8181 (packHex 0 [
                0x10000000000000001daa0f,
                0x405db6a64b9f75f021c008ca03010002365770ebb225e9fe]))))
          (.node
            (.node
              (.leaf 8182 0x494930d653f6cb9c0)
              (.leaf 8183 (packHex 0 [
                0x800000000000aff90d4fe387db98e2,
                0x96580f632845e84a2fa100c0000000000000005c379be75b,
                0x1e4e444521406d00188f0a080019744aa525816af8580004,
                0x10304000aeb160ad546155bb80840006631f11e52c750f04])))
            (.node
              (.leaf 8184 (packHex 0 [
                0x60000000000028f606e56369b48e1,
                0x57003e2229034102d5f30e081f10c5d69e7484241e080026,
                0xdc4020009e763a0bbcfeb3ac81030006dc020056625e8a8e]))
              (.leaf 8185 (packHex 0 [
                0x400000,
                0x105ca926e56d6a0e3aed5ed910613180d8a007040,
                0x55580d68f1433965bd800013a1840033bcd0c898f21f44e6])))))
        (.node
          (.node
            (.node
              (.leaf 8186 0x10006df8501a765cc4648)
              (.leaf 8187 0xb80f8f6d6107d75018))
            (.node
              (.leaf 8188 (packHex 0 [
                0x100000000000117727d474a22,
                0xb25e063d153d8c2108e10f200402000386a68846842802d4]))
              (.leaf 8189 0x1004e92fcecf1ecc1ea7c)))
          (.node
            (.node
              (.leaf 8190 (packHex 0 [
                0x20000000000027d753ac8ad,
                0x9942ac7077c8d846e09d80b4f8b203800000000000025817,
                0xcd69b700b329039cc985f060e032c90386c0360785929879,
                0x1a0a0001dc0072022850155ff63c1437f5bb89e0007ff102,
                0x100b7b51955c4573ef00008f8610006254988b6ecf557e,
                0x18208000e9dc1ceb56c3a0ff408800090a7e203546cf85ca]))
              (.leaf 8191 0xf0224701f2e73f3a6))
            (.node
              (.leaf 8192 0x100030d49ee75a569e346)
              (.leaf 8193 0x302b2fe97abcd7c96))))))

/-- Kernel-checked Algorithm 1 certificate for `8130 ≤ b ≤ 8193`. -/
theorem certChunk_127_ok : ∃ node : CertNode, verifyNode node 8130 8193 = true :=
  ⟨certChunk_127, by decide⟩

private def certChunk_128 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 8194 (packHex 0 [
                0x20,
                0x133cd11377186d529c0005a42010002135f6501ff0121b0]))
              (.leaf 8195 (packHex 0 [
                0x60000000000009a782283176e861a,
                0x465d87b62342a58202bd8e0805a616f513685ceae170001e,
                0xe44020005f875a7388f950fc00830048cefd20e36bcb7ef2])))
            (.node
              (.leaf 8196 0x54a55a9dedb948142)
              (.leaf 8197 (packHex 0 [
                0x20,
                0x10c082965e9f9146940005c6201000bde7a7c246901723c]))))
          (.node
            (.node
              (.leaf 8198 0x2102a6e73f7920b7e)
              (.leaf 8199 0x37e98bd9736181c6e))
            (.node
              (.leaf 8200 (packHex 0 [
                0x8000000000000001314d98521f080a563388e034800b8,
                0xe0506002cbb298397d03276f4105000570adc1aeac19a816]))
              (.leaf 8201 0x923446ddc61d3277e))))
        (.node
          (.node
            (.node
              (.leaf 8202 (packHex 0 [
                0x1000000000000000aa6b29,
                0x317bbf606495bef02c200db9e3010002241ca09b021e45a2]))
              (.leaf 8203 (packHex 0 [
                0x800000000001880f44fce0ad,
                0xd3faab640fe38c610f411a1e640100084fb6fe8742778140])))
            (.node
              (.leaf 8204 0x100048cd1fe42ad89499c)
              (.leaf 8205 (packHex 0 [
                0x1800000000000a9cf7846f0c7,
                0xea674b8f92e189d0c4a0a4f1e3830002c1d7ac93b4e01a5a]))))
          (.node
            (.node
              (.leaf 8206 0x6f3f600af320bfb3e)
              (.leaf 8207 (packHex 0 [
                0x200000,
                0x1c0de0f250bcc61d4429a891717c200c2016f07020,
                0xf7536b16d67e35d0c0001e21820003752b2d14a76083d2])))
            (.node
              (.leaf 8208 (packHex 0 [
                0x40000000000000007f800653d4bf5e19a54c60300009e,
                0xa4502002d5fb17d73b084a64c102003336969b524b7622fa]))
              (.leaf 8209 0x241c70c005a37e3bc)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 8210 (packHex 0 [
                0x205249,
                0xd78e3f069b06ea000c8001ac228300026cee83059c9992de]))
              (.leaf 8211 (packHex 0 [
                0x6000000000000462cf7c00e50182c,
                0xb7f1d5861e421f81647a0e080301c72960277a7368980018,
                0x2c402002211321db68014495c0830007e5701a61b77075d8])))
            (.node
              (.leaf 8212 0xc7ceda34ffde4c9ee)
              (.leaf 8213 0x1001bcc75ae51a8ad48c2)))
          (.node
            (.node
              (.leaf 8214 (packHex 0 [
                0x8000000000002a5b6290faa4,
                0xc08de3181f1f88409a006dcde381000215f0ae6da7fe2788]))
              (.leaf 8215 0x26ed21a4615b159c0))
            (.node
              (.leaf 8216 (packHex 0 [
                0x60000000000052d4393f71cb8b659,
                0xbf61ec762b037d8330330e080b3be811d758607cbb20002a,
                0x402000d8c8d5c1da4a8ca3c103000cca5943246eba2656]))
              (.leaf 8217 (packHex 0 [
                0x10000000000000001098f9,
                0x967c3d21081a9a701980057dc281000b0df93352a5586d1c])))))
        (.node
          (.node
            (.node
              (.leaf 8218 (packHex 0 [
                0x80000000000142b60c816127,
                0x1dc509b27b5f8dd13d816e9cc40100020a5e4e09123bdca6]))
              (.leaf 8219 0x141e364b17fd76f8fc))
            (.node
              (.leaf 8220 (packHex 0 [
                0x10000000000004a,
                0x831be7323d99bee2713cdb627c31d82a3220e1abca412dc3,
                0x47a0a1d98680548010150a1400b4d37f876475d83b600003,
                0x1030a006039aaa6f8087cc4fc0880002a4562800606823ce]))
              (.leaf 8221 0x1002a2f2faef76f1cae00)))
          (.node
            (.node
              (.leaf 8222 0x2a625adf9c7a4f208)
              (.leaf 8223 (packHex 0 [
                0x20,
                0xada1692cd7fb67e404000df02010003cc0d95ffaf8143fe])))
            (.node
              (.leaf 8224 (packHex 0 [
                0xa000000000002ba7d1c57fa42b1749,
                0xd34dfb62c83aa8375fa0e1000000000000000212e371a6b0,
                0xd56cb49a62c097002a348c0c0026aa84f879000bd4200010,
                0x144060029ca5aff868b74a9d410500039e3436c5bd01e01e]))
              (.leaf 8225 (packHex 0 [
                0x10dfd4,
                0x4b44182af8cbe800be0018922810007269b4fe9641fceca])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 8226 (packHex 0 [
                0x10000000000000012623a9,
                0x6d1d2d0a3488e9902be00d98030100042ccac5d264249b1e]))
              (.leaf 8227 (packHex 0 [
                0x200000,
                0x24a91e1c18c742b5d93cbe30c40cb806e2187020,
                0x10115880dca2e8edac0000e01820002b8faec85c47ec054])))
            (.node
              (.leaf 8228 (packHex 0 [
                0xa0000000000001,
                0x20c02e970dfe2fa726fea6a1a01b980fc538e130089d3a86,
                0x7e78fef9180052800f738a0c0027fddd52d93f41bab80007,
                0x90306009c6d40158427709fec105000b7ec170647ca82378]))
              (.leaf 8229 (packHex 0 [
                0xc0000000000000047398e93cd64a33a6c2d92075002bd,
                0x18608000d40d58192ae05f76410700053821b5c0cad206e4]))))
          (.node
            (.node
              (.leaf 8230 0x70ef2a6be762b1eca)
              (.leaf 8231 0x87dc146e9cdd58a02))
            (.node
              (.leaf 8232 (packHex 0 [
                0x200000,
                0x14ea59383b5c1f63d6202c29d1601cec1b0cd87020,
                0x7c617a7ff19a2d0700001bc18200039760ae980b1d885a]))
              (.leaf 8233 0xd4bb6ebe8dce549c8))))
        (.node
          (.node
            (.node
              (.leaf 8234 (packHex 0 [
                0x800000000000038f5b198992,
                0xe657d9a6359086e07800487403810008f9dbbc69cf79365c]))
              (.leaf 8235 (packHex 0 [
                0x300000000001646f5cd4af09d4a72e6dd,
                0xdc8f2603df4603de080438230ab6ef9b91cc104c024c0065,
                0xcc5020003c7ab1dff04067ca810300244714dc966500f0de])))
            (.node
              (.leaf 8236 (packHex 0 [
                0x800000000000eecb19e6be6e,
                0x38c0a03330128c811401224ea401000337f4795aca8657b0]))
              (.leaf 8237 0x200027e39495ac742b2c4)))
          (.node
            (.node
              (.leaf 8238 (packHex 0 [
                0x20,
                0x53be2555d6eda553cd800147e2010003bb9e413a824253b6]))
              (.leaf 8239 (packHex 0 [
                0x80000000000002da872626a1,
                0x63c4bb0ad5a5861065003654e381000ce3e3d69bc062d54c])))
            (.node
              (.leaf 8240 (packHex 0 [
                0x200000,
                0x2a27695845114ac1bdd71e5f0ce0da007b7f07020,
                0x14703613652178fdc00000ec182000338acef8d8ac6acd4]))
              (.leaf 8241 0x12d8e8371ac8055998)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 8242 0x100020f5a9b5113f1a5b2)
              (.leaf 8243 0x2820520169377891a))
            (.node
              (.leaf 8244 (packHex 0 [
                0x442f0d6c01d404f65a3c402200059,
                0x90502002aed6fb56cfe37ee3c10200020454a92b0e622ffc]))
              (.leaf 8245 0x500038ebb05d0f439a278)))
          (.node
            (.node
              (.leaf 8246 (packHex 0 [
                0x200000,
                0xf0bf3fdcbdf9b2176491cbd115a1c2819df107020,
                0x10ae9ef0712f73c5000001b2182000302227fca59ceaca6]))
              (.leaf 8247 (packHex 0 [
                0x80000000000024694f63935e,
                0x133a4706fa4b8970bae0979de3810005e78a739b48b80bb8])))
            (.node
              (.leaf 8248 0x245105781dc9ff9d4)
              (.leaf 8249 0x10002841e2751dfb910c6))))
        (.node
          (.node
            (.node
              (.leaf 8250 (packHex 0 [
                0x20,
                0x3fe337df28b62500ec0006dc201000c60048e5a4033f2c2]))
              (.leaf 8251 0x1d37207f009807ecd2))
            (.node
              (.leaf 8252 0x1000454cda15927e5384e)
              (.leaf 8253 (packHex 0 [
                0x600000,
                0xef1702f13727d499fe8f3650e00f680977ec7080,
                0x44e820d076ebb5cb0c0001061860005a02558ec42d68da4]))))
          (.node
            (.node
              (.leaf 8254 0x2e652f468af2ae7da)
              (.leaf 8255 (packHex 0 [
                0x180000000000,
                0x68b3ca80f9db3547f0bb43943c043602bef01c28000000,
                0x20f4a737e9df8c993ea9881020040e0182004851,
                0x15bbd603d886d30002fe080c0015be2324d27e3661080002,
                0x3430600143c23db8f9ef6921c0860002651ac1a24116ab0a])))
            (.node
              (.leaf 8256 (packHex 0 [
                0x400000,
                0xd38ee82b228b2f18b62126f0ca0d4807645c7040,
                0x8aa4d7087b03ab6fec0000e81840007a7fb2b36e2dfe166]))
              (.leaf 8257 0x684cacf2189555a76))))))

/-- Kernel-checked Algorithm 1 certificate for `8194 ≤ b ≤ 8257`. -/
theorem certChunk_128_ok : ∃ node : CertNode, verifyNode node 8194 8257 = true :=
  ⟨certChunk_128, by decide⟩

private def certChunk_129 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 8258 (packHex 0 [
                0x20,
                0x58d6a68099e0a27b5400086e20100048f43c6367543f85e]))
              (.leaf 8259 0x289d5f4516d3917e6))
            (.node
              (.leaf 8260 (packHex 0 [
                0x1047cf,
                0x6dc78188c28634600c6001aac281000717fe3e7a6deacbf6]))
              (.leaf 8261 0x10003f63fa4a60fe47dfa)))
          (.node
            (.node
              (.leaf 8262 (packHex 0 [
                0x800000000001b3ce642f45b1,
                0x5b05b2a05c1f8f1165e1bf85a401000310fa122e6823a5ba]))
              (.leaf 8263 0x12de192227a61adf6a))
            (.node
              (.leaf 8264 (packHex 0 [
                0x20,
                0x3cb15ec3197b335f4c000da0201000b939df2850e949fd6]))
              (.leaf 8265 (packHex 0 [
                0x200000,
                0x721a6a30ed931c207968a7a2b1b827502d1c308020,
                0x309e2d296fde6374400023c18200033ad3f2c1a2a196fe])))))
        (.node
          (.node
            (.node
              (.leaf 8266 0x10004a574a993a74f2316)
              (.leaf 8267 (packHex 0 [
                0xc000000000033fa,
                0xef652af6327e1b9677697633046d84bdad90140000000000,
                0x1b83d7a6cde7ef6326a68940ef805b1b8c103c4f79d4c,
                0x397155771080328006d68a0c019783e10750ec93e9000004,
                0x18306002c860b0dea3ecf44fc106000ae0cccc3f4c1202c6])))
            (.node
              (.leaf 8268 (packHex 0 [
                0xc0000000000047d,
                0xc1e7575e71c307fbf6b2f63684d7057fb890140000000000,
                0x1338a6f6a603f19fd8292841020067178c1026e8c2ea3,
                0x219a47b2f8803580078c8a0c001681d2b306a0c601980004,
                0x6c306002807fcfc1508620a38106000ca77dc37f5547e4f0]))
              (.leaf 8269 0x2c4dd77dc91cfbdd6)))
          (.node
            (.node
              (.leaf 8270 (packHex 0 [
                0x114bc2,
                0x5939988d1aa9a3a01020029202810007cc64eb8b5499c7a2]))
              (.leaf 8271 0x320a10dcb41c30a26))
            (.node
              (.leaf 8272 (packHex 0 [
                0x20,
                0x4c7ed69437c0ee6aa000092e20100091a435e9ef1a1981e]))
              (.leaf 8273 0x1000e101e4e9ec0eafb3e)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 8274 (packHex 0 [
                0xa0000000000001,
                0x92562ef8ffbd3f526e9df761b81df8121690e11001a0cec5,
                0x1d4c39dcf9005800113d8a0c00200e5cc3ff43a792480008,
                0x3440600105b4ede39df749ec4105004f3d1bc4a8e6cc41c4]))
              (.leaf 8275 0xc99104209d001762a))
            (.node
              (.leaf 8276 (packHex 0 [
                0x23e6ef,
                0x8ab64cdad6b0362011c0030582820007248ff5429a40f4ae]))
              (.leaf 8277 (packHex 0 [
                0x240000000000000bf498bcf742c,
                0xa1ac44e89c15480a3900c1800cbbefffd040b3f7600000e,
                0x6040c001914c324fa20da0f5008a00020fbcf06136282e46]))))
          (.node
            (.node
              (.leaf 8278 0x49520cc13f6fc98de)
              (.leaf 8279 (packHex 0 [
                0x140000,
                0x364c09b3fbdf2d5bddc231149c870d1f123ffa2020,
                0x12268d8261032f6535d32981e100b74b181,
                0x81713d8a0fc90f2fb4210003980808005cb8c085c375aeaa,
                0x982040003817382c096f7ad440850007e760aa3182be969a])))
            (.node
              (.leaf 8280 (packHex 0 [
                0x2400000000001df5711d4663,
                0xb2639497edce1c6989440a39942040000000000000b5b56c,
                0x209c6530a765cca9d864068c039bcc387000000000000001,
                0x3dd8eea516d451f2e7f9b024e00a302306043326a52bed38,
                0x20bb1800d0001cc2285002667f68483387d3f52000289102,
                0x8017874e9f9d3d4df1490000390614003c86104d4a2d84e8,
                0x6820a0033e8ae22c06add4f0c089000d827b032fe917598c]))
              (.leaf 8281 0))))
        (.node
          (.node
            (.node
              (.leaf 8282 (packHex 0 [
                0x100000000000000,
                0xcfa2e408858efc6e38a93e61901a300e6fa0e1845adff244,
                0x5fe6e5961a00340007310a1400729d4f9ec8dda91a500001,
                0xc830a001840f9c52099423c5408900033d0bf3274c313506]))
              (.leaf 8283 (packHex 0 [
                0xa00000000001e0b385cf9636b3c84f,
                0xf9a0bc643868f8920be101000000000000002871fa283fb8,
                0xa08d76c8e2c0f0805bab0c0c08b2d60bd90a9a884a78001c,
                0xc4404000a9ab7ac9242d48b141050007dec9cd6161d5a202])))
            (.node
              (.leaf 8284 0x100024cf1cb675f6855da)
              (.leaf 8285 (packHex 0 [
                0xc0,
                0xe696f0883e3c26018400073020a0002dcc6c46fdf564aea]))))
          (.node
            (.node
              (.leaf 8286 (packHex 0 [
                0x80000000000d8b97ad9fc9ba,
                0xba804701553b8f9175c1e139440100021667ef56b04f0cd6]))
              (.leaf 8287 0x101a68f53cfe90d05a))
            (.node
              (.leaf 8288 (packHex 0 [
                0xa0000000000001,
                0x93bbe48c600bf6526b3a2a21b81e00121bc8e1172d98df16,
                0x6e24c4a1b80580011410a0c0032c8ae96e71567bc000008,
                0x384060026ebfba5d4e1c4649c1050002d6bec23ffa06f492]))
              (.leaf 8289 (packHex 0 [
                0x1000000000000000201ce9,
                0xe9d0fe7e096dcb102300094ea301000a260251bbaa88b178])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 8290 0x10002746c7c5866e3cff8)
              (.leaf 8291 0x25e2cd8d0f02d61a2))
            (.node
              (.leaf 8292 (packHex 0 [
                0x800000000000166e7abe4bda,
                0xa01836cdf24c8b60f200e931e3810006a09b8c79cf07e7fa]))
              (.leaf 8293 0x10005566ebf3fb26913d4)))
          (.node
            (.node
              (.leaf 8294 (packHex 0 [
                0xc00000000000e10,
                0x2b68d41ba545906200c3763684d905836890140000000000,
                0x3e04cc88f9aeee4878c08ec10280674f0c1025f5df743,
                0x89ac3ae0db803580078f8a0c004e0d92f0865a4c4e900004,
                0x6c3060004dc56f429abf615ec1060004e2fce3818f3f2f56]))
              (.leaf 8295 (packHex 0 [
                0xc00000000000454,
                0xa36ede47eab025cb38e79e33046f84c11a10140000000000,
                0x97163e978459aa0644ea1bc0f0005b500c101c696ce5f,
                0x4d8e273ac700328006d98a0c000f834ec617572e24900004,
                0x1c306000252edca512552cd04106000800d40c037ea97f1a])))
            (.node
              (.leaf 8296 (packHex 0 [
                0x10000000000000f7957d1cd2b,
                0xc49a0f5d4d3887f0916063c8e38200035996122f7e691354]))
              (.leaf 8297 0x70d2575b60a0e2820))))
        (.node
          (.node
            (.node
              (.leaf 8298 (packHex 0 [
                0x800000000000013f1da7c526,
                0xdf733deba5c285d05e003040438100027ceba3c20140dc4e]))
              (.leaf 8299 (packHex 0 [
                0x200000,
                0x138529039404aa59a329aeae117a1fd41fb8a47020,
                0x48757d8d2678ef9fb40001e018200033503387c964b5170])))
            (.node
              (.leaf 8300 (packHex 0 [
                0x202529,
                0x3fd053d50fa511400b800175828300055d40b731009f75b4]))
              (.leaf 8301 0x10004b922f30a032399e6)))
          (.node
            (.node
              (.leaf 8302 (packHex 0 [
                0x1565c4,
                0x65ed2d73cc434ee01aa005e7028100031a17620f03539a90]))
              (.leaf 8303 (packHex 0 [
                0x1f5690,
                0x9bad8f2cd8d196401ae005fe028100033c0330617c689634])))
            (.node
              (.leaf 8304 (packHex 0 [
                0x1603e3,
                0xcc835b506be60c6018a0053402810002008fe74cb18c5a56]))
              (.leaf 8305 (packHex 0 [
                0x20,
                0x1e3172d8eaeead63c9000132620100024cc52558565e2eda]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 8306 (packHex 0 [
                0x40000000000000012c41a5014f47fa630ed76039400d5,
                0xc0502003dfb0e1c481ad31880102000d5384917907f424f6]))
              (.leaf 8307 (packHex 0 [
                0x180000000000,
                0x4e3f6062b861fdc5098f61dc3c043902c2a01c28000000,
                0x4a0407b35e9e03eee3d878102004126142005c17,
                0xfbd00b728aa701000300880c005c01875226342fc7800002,
                0x34306001f85cfb4462d51952408600044daa34813ee834f4])))
            (.node
              (.leaf 8308 (packHex 0 [
                0x4000000000000005c69663be14eaa80cc692606dc0276,
                0xbc6020020d7d2788a980b9fc010200038889dbdce53dcbec]))
              (.leaf 8309 (packHex 0 [
                0x600000,
                0xd3885e0d23c2d29352cd6e30e20f740985a07060,
                0x1757f3eeb98f0d89b4000106186000686507ce13929f16e]))))
          (.node
            (.node
              (.leaf 8310 (packHex 0 [
                0x111b46,
                0xd623b5584ed928400e60021c2281000a56fd8d892c72cb16]))
              (.leaf 8311 (packHex 0 [
                0x20,
                0x1172a03a9d315ec7f8000838201000d77c1aaf946a1f230])))
            (.node
              (.leaf 8312 (packHex 0 [
                0x200000,
                0xa90c6841a6ddbc2fd4606e9071f22eb83c233c8020,
                0x1f2c0fa4574aaa04fc0002941820007d2546ab59b440ee8]))
              (.leaf 8313 (packHex 0 [
                0x10000000000000024ceebc,
                0x9c4bf996e62c5f5030e0103ea301000373f23f4a5dc5fb9a])))))
        (.node
          (.node
            (.node
              (.leaf 8314 0x356104b0f25072196)
              (.leaf 8315 (packHex 0 [
                0x20,
                0x2e0bf7e604ee7fb757c000de2201000330fd456105bbcf62])))
            (.node
              (.leaf 8316 (packHex 0 [
                0x40,
                0xb143f311e95dee4d6c00140c203000624f9bf82e06bcfe2]))
              (.leaf 8317 0x3a7d25ed8020218fa)))
          (.node
            (.node
              (.leaf 8318 0xe267c7f6ac7d396a0)
              (.leaf 8319 (packHex 0 [
                0x20,
                0x3d66d6a5ba20a5186680014a2201000320aba3d4f3fb3e3e])))
            (.node
              (.leaf 8320 (packHex 0 [
                0x2000000000000000f3e886,
                0x2275d88730c3b7f03180109323020004a4b9e683d274fc5a]))
              (.leaf 8321 (packHex 0 [
                0x800000000000000064d5ae1bce2963aba761e03f800fd,
                0xe05060038a9d8047bcf96204c10500168466f5070528c4ee])))))))

/-- Kernel-checked Algorithm 1 certificate for `8258 ≤ b ≤ 8321`. -/
theorem certChunk_129_ok : ∃ node : CertNode, verifyNode node 8258 8321 = true :=
  ⟨certChunk_129, by decide⟩

private def certChunk_130 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 8322 (packHex 0 [
                0xa00000000000212bf2c4ea89e85c4d,
                0x7dd02622582e38253aa0e100000000000000012a783308b2,
                0x98c658c1b8c07c801eb58a0c007c2c2e3f18ac78f2a8000c,
                0xa840600b062b1559d3096e7e410500098ee59bc2058f184e]))
              (.leaf 8323 (packHex 0 [
                0x20,
                0xba1544c4b14b8e77400008c22010003d952b542440090ce])))
            (.node
              (.leaf 8324 (packHex 0 [
                0x800000000000000052d4a858379f0a3df18960440011b,
                0x38606000dd40427fa8291e0bc1050003cdbbd907bcaffd06]))
              (.leaf 8325 (packHex 0 [
                0x600000000000193d86b75c6124207,
                0x9215cf4e27c31d02a2fe8e080480ea9b8162ebf4ef880024,
                0xfc4020006485e6529a68610f410300059245fcc7b61341f2]))))
          (.node
            (.node
              (.leaf 8326 0x41890ef24c51577e6)
              (.leaf 8327 (packHex 0 [
                0x10000000000000004f95cc,
                0x9e9fe8482ab1cc302280091b63010002e051b1710e0bf9f6])))
            (.node
              (.leaf 8328 (packHex 0 [
                0x200000,
                0x1ffe3a9a867b42053ca3269310c13b80e48107020,
                0x8f69361c595da61cc0001421820003a53a65fd7a0e4676]))
              (.leaf 8329 0x7b03793cf9e91585c))))
        (.node
          (.node
            (.node
              (.leaf 8330 (packHex 0 [
                0x400000000000000df423e8f7e26cde1a0223e07e8031d,
                0xa0602000ed774d2fbc5a04b74102008601c05a06cbbe5bb4]))
              (.leaf 8331 0x3a9c43916fb4edef0))
            (.node
              (.leaf 8332 0x5a13b6689fe5d6eac)
              (.leaf 8333 (packHex 0 [
                0xc00000000000000b21c859225d2c0180f8f86075c02c4,
                0x786080009023a4c22ae80e128107000319a717cfaad7c3b0]))))
          (.node
            (.node
              (.leaf 8334 0x74e16bb2867b5058aa)
              (.leaf 8335 (packHex 0 [
                0x6000000000000d0703dc1250237c3,
                0x150b2f7e23c2af020f1e8e08065b0554d380fa22dd78001f,
                0x5c40200156aaa14e8752253fc083000495ba5958b8edeae2])))
            (.node
              (.leaf 8336 (packHex 0 [
                0x10000000000000011c9d27,
                0x5b4a459199c187d03a8015e703010018d7f8e071c62afe56]))
              (.leaf 8337 (packHex 0 [
                0x18e81f,
                0x1b7cb37d8fedd36019800585428100031b865ae03ee66308]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 8338 0x554c9aab7eb90cc14)
              (.leaf 8339 (packHex 0 [
                0x400000000000001b996fb4c6ee6e75f4ec27a08500363,
                0xec60200166c95b6682ac6b17c1020003f50a603509b4758a])))
            (.node
              (.leaf 8340 (packHex 0 [
                0x6000000000002313d0daaeb81c247,
                0x483018ca2482c7022d860e08091a559cd216297825a80020,
                0x8c402002240f991d7591ba45c0830003d902e69a8d220476]))
              (.leaf 8341 0x41e1994ffbb416740)))
          (.node
            (.node
              (.leaf 8342 (packHex 0 [
                0x80000000000198d250a4cced768a0c,
                0x6e8a9c63b857a86c2a1100c000000000000000d70843eedc,
                0xb84a4fb34c08100208f8a0800687a9a4d828bb267b80004,
                0xe430400021aafa84347801a0c084000767fc061cee420f58]))
              (.leaf 8343 (packHex 0 [
                0xc00000000000001e37986d1487,
                0x5610c7ed6bc0fb8062ad0c080080466a89e940f4dee0000a,
                0x4040400087f7c70f18a1162180830003eed83af459f039b0])))
            (.node
              (.leaf 8344 (packHex 0 [
                0x100000000000000083fc9e,
                0xb2d52f5ba600b23027800b6a830100038966eafb0a4ff106]))
              (.leaf 8345 (packHex 0 [
                0x1000000000000017ca0f884d6,
                0xf30f3e5811c986706d603e1663820024674d36f5570ac72e])))))
        (.node
          (.node
            (.node
              (.leaf 8346 (packHex 0 [
                0x10000000000000006fbe87,
                0xaa686d3c05a705f02ba00d7003010041fc1110ea6693a930]))
              (.leaf 8347 (packHex 0 [
                0x1084ac,
                0x8fd54c357471ca600e4002158281000422d05220fb5d49fe])))
            (.node
              (.leaf 8348 0x10007e5953b7726120a96)
              (.leaf 8349 (packHex 0 [
                0x18000000000085f496f2bed98,
                0x65f4594c5477902189e20d1c84030003313062440688a0da]))))
          (.node
            (.node
              (.leaf 8350 0x48bada5a440ff88cc)
              (.leaf 8351 (packHex 0 [
                0x1000000000000001410764,
                0xa28d60062a68ce303240110a230100126508495cfb27e768])))
            (.node
              (.leaf 8352 (packHex 0 [
                0x400000,
                0xb6100c0594ca35081f7e7f10dc0ef80906147040,
                0x191e8116a342e178000010018400042d9902a7a1d66dd8]))
              (.leaf 8353 0x323dfe1a8772c60a0))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 8354 (packHex 0 [
                0x1800000000000055a55a29e1ada,
                0x6990111125c16a00b51c0c1000bbd9314302c973f758000f,
                0x6040800150588b722798ba8ac087000386d34aaab7409e68]))
              (.leaf 8355 (packHex 0 [
                0x20,
                0x693d56877b0526f1c1c00140220100030adbd2a429dbeeb2])))
            (.node
              (.leaf 8356 (packHex 0 [
                0x100000000000088fca4026377,
                0xc9203652f2c68b10e800d972c3820002be2e2412a23ea77e]))
              (.leaf 8357 (packHex 0 [
                0xc0000000000053c,
                0x8b10ee27cbbfab14d942662fc40b8413830e140000000000,
                0x286a48849f6e9752977cc0c0de00504e8c100eb7c1006,
                0xc515ae4a93002f80062e0a0c001371b00fa9fa78a4700003,
                0xcc306000459caeae2dee61ef410600042c5255249c108d54]))))
          (.node
            (.node
              (.leaf 8358 (packHex 0 [
                0x20,
                0x1b4e2c1b642b0557f4000584201001334b09bbf7beef9a4]))
              (.leaf 8359 0x703edd7b741b85596))
            (.node
              (.leaf 8360 (packHex 0 [
                0x80000000000001,
                0xc1da060568c51abd444325e1c41f00132150e0c3c84faad0,
                0x6a901b4016803b0008e10a08006b040e34ee59a2fca00002,
                0xc304000159dd5806b200df3c0840003f8eeac940572d822]))
              (.leaf 8361 0x2a9f3b6a3b6609e3a))))
        (.node
          (.node
            (.node
              (.leaf 8362 0x10004a2308434d54acaae)
              (.leaf 8363 (packHex 0 [
                0x400000000000000228537d69efaffba7285ce059c01c2,
                0xa4602002135f6d8cfe0fb53241020005a40a7e888ba996ce])))
            (.node
              (.leaf 8364 (packHex 0 [
                0x40,
                0x164dde731324f68924000580203000f3119fc4713214372]))
              (.leaf 8365 0x1000c6a0f059d2aeda5fe)))
          (.node
            (.node
              (.leaf 8366 (packHex 0 [
                0x200000,
                0x9c00bf2aad4aee3f8d794bd114a1a641738e07020,
                0x32b96ec5a01586a02800019a18200049fb74e17f056c57a]))
              (.leaf 8367 (packHex 0 [
                0x10000000000000141daaef,
                0xf4045f02483173b0566029dfa301000257f8131f98ea5528])))
            (.node
              (.leaf 8368 0x306b210d407b9ff3e)
              (.leaf 8369 0x25674ca723130f9f4)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 8370 (packHex 0 [
                0x6000000000000478657508a33ab73,
                0xb9a975c61f82408189768e0802b259e4f485a74b48b80019,
                0xcc4020000ecdb9d9d4e987e4c083000892ab6654d0a97766]))
              (.leaf 8371 0xaa0a49cf34a2063042))
            (.node
              (.leaf 8372 (packHex 0 [
                0x2000000000008102a97e3c9d0b6be16ccffedc6,
                0xf8a000b9abf2038000000000000317de7362e9dbe4f8955b,
                0x9b85f0624033e9e38600000000000000072392006b7d461d,
                0x95bccb01e200741e28502066a10b2ab112d927800081d102,
                0xe49156488b5d775a100009106140aedf6753cedb9f596,
                0x802080020cb946fc6d2e87fdc08800024e0ad984def23c86]))
              (.leaf 8373 (packHex 0 [
                0x80000000000002,
                0xb378a8f96685015efaad3fe1dc2138157520e0c22ff46f23,
                0x9b889e13a1003e0009ad0a08000119bf3e2bd0eec3b80002,
                0x2c3040004a85ed475d8d4edc00840004864437336295a2ae]))))
          (.node
            (.node
              (.leaf 8374 (packHex 0 [
                0x1a7f89,
                0x12a72b344f1267e0144003c4e28100070bed51287fde61da]))
              (.leaf 8375 (packHex 0 [
                0x100000000000000017e858,
                0xc97324992c5058b01e80076c42810002b82f9c8ec726d0da])))
            (.node
              (.leaf 8376 (packHex 0 [
                0x1000000000000005919507,
                0x93550cfe6eecee903500128d6301009b661199085fc561a4]))
              (.leaf 8377 0x97c75e2e7dda8781e))))
        (.node
          (.node
            (.node
              (.leaf 8378 (packHex 0 [
                0x200000,
                0xe800f6f13496b7b0b97ff50b80ba805f3387020,
                0x109a60096155ddee40000d01820003934f6fa0aaa992c6]))
              (.leaf 8379 (packHex 0 [
                0x200000,
                0x341e3034bb6c364b8fc100d8719a238c2621b08020,
                0x3f4c5069cea18dfb5400020e182000b1f3ce5efbb72816a])))
            (.node
              (.leaf 8380 (packHex 0 [
                0x800000000000d9c80203c05e,
                0x558f50c707858bf103410578e3810003f557245e7fd66d96]))
              (.leaf 8381 (packHex 0 [
                0x40,
                0x191a0416a58443f66ec0010fc203000359986c7c18a65786]))))
          (.node
            (.node
              (.leaf 8382 (packHex 0 [
                0x40000000000000019e8173c624aed9443c562058c01ba,
                0xa860200208b7b39863436bd9c1020002bf4171134845d2ca]))
              (.leaf 8383 0x787b7aad8bba42fa8))
            (.node
              (.leaf 8384 (packHex 0 [
                0x2000000000000003fc82ac,
                0x7f7a8cd1da5567049401fd2630200034f4f0ad7f38dc7da]))
              (.leaf 8385 (packHex 0 [
                0x20,
                0x1010a1db2a04f61fc3c00036e18100026694467b9b5874b4])))))))

/-- Kernel-checked Algorithm 1 certificate for `8322 ≤ b ≤ 8385`. -/
theorem certChunk_130_ok : ∃ node : CertNode, verifyNode node 8322 8385 = true :=
  ⟨certChunk_130, by decide⟩

private def certChunk_131 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 8386 (packHex 0 [
                0x200000,
                0x1c0b5e45acc1eadde4f152ef4b22a364c4d40888020,
                0x2b90b53130310bf2fc0002ec182000d8e7697e39df7de44]))
              (.leaf 8387 0x2807795fae14f9eca))
            (.node
              (.leaf 8388 (packHex 0 [
                0x80000000000005039f1b62d7,
                0x4f37dc03d280879088c05a14238100050959dbc3e2a6b10e]))
              (.leaf 8389 0x3e9a84604cea9a31a)))
          (.node
            (.node
              (.leaf 8390 (packHex 0 [
                0x800000000000fb25068bc682,
                0x8fdf5d9e69218a50d260b8a7e38100028a255e191784f6ae]))
              (.leaf 8391 (packHex 0 [
                0x800000000000024f6780b06a,
                0xeb1613a1a8cb861063e0355a2381000361df1f0a94dce54c])))
            (.node
              (.leaf 8392 (packHex 0 [
                0x3000000000014866c6a8fdba2aeb2156c,
                0x7b8b22034dc49e2348043cb38794909f1c1d1a1402100055,
                0x44502000badd984a46cb9118c1030008c2c269ade6888a96]))
              (.leaf 8393 (packHex 0 [
                0x200000,
                0x32826a9d054ddbb30529bdb111614d40fa5c87020,
                0xb2d64e63ca2f95504000150182000228d1fad126ca042e])))))
        (.node
          (.node
            (.node
              (.leaf 8394 0x4e17b05c1ce482064)
              (.leaf 8395 (packHex 0 [
                0x80000000000000aac116474d,
                0x7d115723727685c05da02ff8a38100044375225702437fe2])))
            (.node
              (.leaf 8396 (packHex 0 [
                0x40,
                0x35462c2f974cc6c1aa400124220300031a1f95e870be833e]))
              (.leaf 8397 (packHex 0 [
                0x10000000000000005f1c0b,
                0xedf4d567cce837b020400826c281000644108bbd9c0a53be]))))
          (.node
            (.node
              (.leaf 8398 (packHex 0 [
                0x300000000000c5b6fdad6c309ae8a34f4,
                0xee171de2c2c36c9288044b98c142e0bc1642a3dc01d40045,
                0xd850200344350423ee0374e5c10300033a34ef38244c247e]))
              (.leaf 8399 (packHex 0 [
                0x6000000000000c2c56b8806467bfc,
                0x46d8f256204254019f798e0806ca66582c64beffbd70001a,
                0xc0402000ee9219f69d10f6444083000302e50ea044df5fe4])))
            (.node
              (.leaf 8400 (packHex 0 [
                0xa000000000019a74f8b37ea884f000,
                0xa8e99ce3604c90564f19010000000000000015e2fe1ac068,
                0xbe62b8c67ec0ba803c278c0c015d681c0011578524280014,
                0xf4404000f7f0f08f75ef59478105000b410815dfe538d994]))
              (.leaf 8401 0x36fd7cd6016a92d7e)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 8402 (packHex 0 [
                0x8000000000003c112b137662,
                0x5f95aeef68658920b1008a68a381000271890f1afc96aa72]))
              (.leaf 8403 (packHex 0 [
                0x800000000007465a677ffd4c85c72d,
                0xd1ac0623bc58206d167100c00000000000000132c5635705,
                0xe199ee37c6c0818020c20a080064b314227850c696a00004,
                0xe8304000a2fae2f18b58a67b408400032f0526782b52e0ec])))
            (.node
              (.leaf 8404 (packHex 0 [
                0x100000000000,
                0xa5924895902815aeb4975cc16880b3ca8c0c04cc380b1,
                0xe2f7c705b5802e8005f48a0800201beed08c7dc65f280001,
                0x94304000bce7b8e53cd8afc4808400023707cef06b1f1ca4]))
              (.leaf 8405 (packHex 0 [
                0x60,
                0x234c47afd93a77221a4000d1a2050003160d3fe098bff838]))))
          (.node
            (.node
              (.leaf 8406 (packHex 0 [
                0x300000000000184948ac499b46d86cb89,
                0xfea31a62528291334804071a8b0686d8c129742401a00039,
                0xa45020002118374aa3107f2ac103000a1f6e767f426bbc92]))
              (.leaf 8407 (packHex 0 [
                0x10000000000000009e9dfd,
                0x3bcc76439b8cdd10240009c66301002737d262a612db1794])))
            (.node
              (.leaf 8408 (packHex 0 [
                0x10000000000000044bbf94,
                0xba99427054d5bfb03d6017b46301000222d827cadabe9f5a]))
              (.leaf 8409 0x75159b573c8727fb6))))
        (.node
          (.node
            (.node
              (.leaf 8410 0x10003b22ec22c4af9c5a2)
              (.leaf 8411 0x8edb275378d1903c4))
            (.node
              (.leaf 8412 (packHex 0 [
                0x400000,
                0x12e73d195934d99c4d37b3acf130176c1309f47040,
                0xee319738a6aa3888c0001721840004b8232612600338d6]))
              (.leaf 8413 0x1000a6b147047c1371e00)))
          (.node
            (.node
              (.leaf 8414 0x71398e9f54caa2202)
              (.leaf 8415 (packHex 0 [
                0xc00000000005114,
                0xa47793cc81f81fd992925e3a054e0667ea10140000000000,
                0x2792d60b3a5354ad2062b7c1168075058c1035a85130b,
                0x242b48191a80390008598a0c0000902ac46969ded6280004,
                0xc4306000923bdd9192be0c77010600025de07405e31b87d2])))
            (.node
              (.leaf 8416 (packHex 0 [
                0x800000000000e3ca9ff444e9,
                0x2168220d40f58cb118c12ac284010004b1b818ba6b42394e]))
              (.leaf 8417 (packHex 0 [
                0x8000000000000337f8186eff,
                0xb16c2289ed51884099806d3903810002c955ae28f43e018a])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 8418 (packHex 0 [
                0x1c00000000000ebb5aa1fde26241de8d41bc4c6,
                0x8210838821c3000000000000006581833689f1013c87be,
                0x6b822c00e94d182cb3da14fa526856cd1ad00940019dd142,
                0x5aa8a540457d7ff2e00016e88100658ca495c86ef0008,
                0x482080024c5078ae8c41b048408700053eed582ab9128eca]))
              (.leaf 8419 0xa58b92627e0a51b92))
            (.node
              (.leaf 8420 (packHex 0 [
                0x400000000000000021d9e83533ad29fc2a41e034000b5,
                0xa0502009698cb48fba9411fd410200033159f3a81ed8679e]))
              (.leaf 8421 0x200032acf828b873b6cf0)))
          (.node
            (.node
              (.leaf 8422 0x2d988c3b7eb51f5d2)
              (.leaf 8423 0x2d4f78582b8c366ec))
            (.node
              (.leaf 8424 (packHex 0 [
                0x20,
                0x43832f67f97427361c0009022010002c30cfca2ad10316c]))
              (.leaf 8425 0x5b915c46217f2a702))))
        (.node
          (.node
            (.node
              (.leaf 8426 (packHex 0 [
                0x600000000000008476903dc93839b,
                0xe434cc861b01d50116ec0e08013035991784c3ce77980014,
                0x80404003533ca71d57df147a40830010392b1c431224c928]))
              (.leaf 8427 (packHex 0 [
                0x8000000000007f4dc6a359405cf8cd,
                0x63b7a3e394530862c7d100c000000000000001eab907b1fe,
                0x45fb53ac67c07c001e678a08002e6e6ef27a71d2b7a00004,
                0xac3040038f2b838904393914408400021e23d03d5b59791e])))
            (.node
              (.leaf 8428 0x1000395b33b8d70fb6fda)
              (.leaf 8429 0x100031362c2a7f12668bc)))
          (.node
            (.node
              (.leaf 8430 (packHex 0 [
                0x20,
                0x173dbd5f9534a9bd194000df820100026ae4e56c61933842]))
              (.leaf 8431 0x3eb7f47ced526716e))
            (.node
              (.leaf 8432 (packHex 0 [
                0x600000000000012012109910a3718,
                0x17acdd821981ae00f1618e08004a2ea001d2a3a1fcf00012,
                0x9c40200089b269a3ed907619c0830023b29cab4f07254a00]))
              (.leaf 8433 0x23638e6cafebf67d6)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 8434 0x2179a0e7382589e82)
              (.leaf 8435 (packHex 0 [
                0x60000000000001d2d77808b8b1061,
                0x66751fb21a81c58107a28e08026c892d6ec9c4b945800013,
                0xbc404000ed93852cf52c08964083000be850401231f5d242])))
            (.node
              (.leaf 8436 (packHex 0 [
                0x100000000000000022e9fa,
                0x8cd8bda2a6f63f701c00066da281000a208888823a23185e]))
              (.leaf 8437 (packHex 0 [
                0x200000,
                0x9a11c83d4f525f1948d1a495319022642417448020,
                0x9d28f6dbe3f6444d80001fe182000395571818c21cff56]))))
          (.node
            (.node
              (.leaf 8438 (packHex 0 [
                0x40000000000000011a81de3d7738a7cabb3ce06200209,
                0xb8602000061c5739a324ef2981020003245c2d108440c5a2]))
              (.leaf 8439 (packHex 0 [
                0x20,
                0x1a04fc397f1a757d6c00040c18100025601cce23844cbb6])))
            (.node
              (.leaf 8440 (packHex 0 [
                0x1000000000000004692341,
                0x79131aae8d5c843044401c4823010008797ce1e7106e8b2c]))
              (.leaf 8441 (packHex 0 [
                0x180000000000,
                0x3688367bc0a7962bcb57f7e3c4384ff03a7541c28000000,
                0xb9f3420821a1a435e29de8129005242182002f4f,
                0x78da14859c056300039e080c0014a26b62e43af689980002,
                0x8830600115dd56709dc185b640860017548dcd869856f766])))))
        (.node
          (.node
            (.node
              (.leaf 8442 (packHex 0 [
                0x200000,
                0x24fb53a65dd9aca973cbf8b0cc0d700789a07020,
                0xb415e9e7a3f66ffc00000e818200259cc33b4b1be4ecea]))
              (.leaf 8443 0x5aad5e6fef900fdce))
            (.node
              (.leaf 8444 0x10003b1ca96d641d9a9d6)
              (.leaf 8445 (packHex 0 [
                0x18000000000002abd0d0206ad,
                0x4f36aa4613f787107c404cd90383000550ad557c4c34f7d2]))))
          (.node
            (.node
              (.leaf 8446 0x3968ae7b32361c2e0)
              (.leaf 8447 (packHex 0 [
                0x400000000000000215399542b6bdce964dcc60718029b,
                0x2460200638f529983dcd372d41020004b5d4ff54a5904392])))
            (.node
              (.leaf 8448 (packHex 0 [
                0x6000000000002828b02130e0aa9b519a0,
                0xe94b1721ee81e386c70808ea241f1ce691fb716c0170002e,
                0xf45060013f739b95fc2f740a810600056294a3180914ae8a]))
              (.leaf 8449 0x1855be72f0b1ea1f8a))))))

/-- Kernel-checked Algorithm 1 certificate for `8386 ≤ b ≤ 8449`. -/
theorem certChunk_131_ok : ∃ node : CertNode, verifyNode node 8386 8449 = true :=
  ⟨certChunk_131, by decide⟩

end Papers.arxiv_2406_06191
