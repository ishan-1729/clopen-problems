# Hadwiger products in Lean

[Manuscript](../hadwiger-product.pdf) · [Two colors](HadwigerProduct.lean) · [Base report](axioms.txt) · [Full project](full/) · [Theorems](full/Product.lean) · [Final report](full/axioms.txt)

The base file defines a clique minor by pairwise touching, disjoint connected branch sets. It proves the product inequality for two graphs covering the complete graph.

The [full proof](full/README.md) allows an arbitrary finite set of colors. In [Product.lean](full/Product.lean), `Hadwiger.cover_product` proves the inequality for covers. The equality case is part of `Hadwiger.minimum_product`, an `IsLeast` statement over all exact edge partitions. Only the number of vertices, the number of parts and the restriction $r\ge 2$ enter that statement.
