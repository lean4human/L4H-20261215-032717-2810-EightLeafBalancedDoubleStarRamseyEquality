# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Ramsey equality for the balanced double star with eight leaves per centre

## Original statement

    Decide whether $R_2^3(D(8,8))=18$. Equivalently, prove or disprove that every edge colouring of $K_{18}$ with three available colours contains a copy of $D(8,8)$ for which some one of the three colours is absent from all tree edges.

## Source or original work

    Amir Khamseh and Mohammad Hassan Safareh, “On (t‐1)-chromatic Ramsey number of double stars”, arXiv:2612.18292v1, 2026-12-11. Page 7, section 9, Problem 9.1, second sentence, the case of eight leaves at each centre.

## Definitions and assumptions

    The tree $D(8,8)$ has two adjacent centres and eight distinct pendant leaves at each centre, with disjoint leaf sets. A colouring assigns a colour to every edge of the complete graph and may leave colours unused. A copy is an injective map preserving the central and pendant edges, and extra edges among image vertices are allowed. The number $R_2^3(D(8,8))$ is the least order of a complete graph at which every such colouring has a copy omitting a colour. Since the tree has eighteen vertices, $R_2^3(D(8,8))\ge 18$.

## Source attribution

Authors: Amir Khamseh, Mohammad Hassan Safareh

Location: Page seven, section nine, second sentence of Problem Nine dot One, for eight leaves at each centre.

Amir Khamseh and Mohammad Hassan Safareh posed the equality question. Trureturing’s blow-up obstruction gives an avoiding colouring for the case of eight leaves per centre.
Amir Khamseh 与 Mohammad Hassan Safareh 提出取等问题。Trureturing 的膨胀构造给出每侧八叶时的避开染色。

Previous manuscript commit: `422f5eabd7361eacbbdfe984c22accf319e60e17`

## 中文题面

判定 $R_2^3(D(8,8))=18$ 是否成立。等价地，证明或否证如下命题。任意把完全图 $K_{18}$ 的边染成三种可用颜色之一，都存在一个 $D(8,8)$ 副本，使其所有树边共同避开其中某一种颜色。

## 中文来源说明

Amir Khamseh 与 Mohammad Hassan Safareh，《关于双星的 (t‐1)-色 Ramsey 数》（On (t‐1)-chromatic Ramsey number of double stars），arXiv:2612.18292v1，2026-12-11。第 7 页第 9 节 Problem 9.1 第二句中每侧八叶的情形。
