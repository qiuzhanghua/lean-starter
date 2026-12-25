# lean-starter

一个最小的 Lean 4 起步工程：同时依赖 [Mathlib4](https://github.com/leanprover-community/mathlib4)
和 [CSLib](https://github.com/leanprover/cslib)（[cslib.io](https://www.cslib.io/)，计算机科学形式化库），
并附一份可以直接上手改的学习文件。

## 环境

| 项 | 值 |
| --- | --- |
| Lean | `leanprover/lean4:v4.37.0`（见 `lean-toolchain`） |
| 构建工具 | Lake 5.0.0-src |
| 依赖 | `mathlib`（路径 `../mathlib4`）、`cslib`（路径 `../cslib`） |

`mathlib` 与 `cslib` 都是**本地路径依赖**，不通过 git 拉取，因此本工程需要和
`mathlib4`、`cslib` 两个目录放在同一个父目录下：

```
src/
├── mathlib4      -> mathlib4-4.37.0
├── cslib         -> cslib-4.37.0
└── lean-starter  # 本工程
```

`mathlib` 自身又依赖 `plausible`、`batteries`、`aesop`、`Qq`、`proofwidgets`、
`importGraph`、`LeanSearchClient`、`Cli` 等包，版本由 `lake-manifest.json` 锁定。

## 构建

```bash
lake build                 # 构建全部默认目标
lake build PreCheck        # 只构建某个目标
```

默认目标在 `lakefile.toml` 里声明：

```toml
defaultTargets = ["PreCheck", "Learn", "Isosceles", "Basic", "DependentType", "PropsProof"]
```

也可以把当前工程留在 `src/lean-starter` 目录里，用 elan 自带的 lake 直接跑。

## 文件说明

| 文件 | 作用 |
| --- | --- |
| `PreCheck.lean` | 连通性自检。同时 `import Mathlib` 和 `import Cslib`，只要它编译通过，就说明两个库的 olean 都能被找到、被正确解析。 |
| `Learn.lean` | 学习用骨架。Mathlib 小练习 + 用 Cslib 定义一个「累加自动机」`Cslib.Automata.DA ℕ ℕ`，并证明两条关于 `run` 的归纳引理；后半部分接着走一遍 Lean 基础语法：高阶函数、`if`、模式匹配、递归与尾递归、`namespace`、`opaque` 与隐式参数推断。可以随意改动。 |
| `Basic.lean` | 环上的等式推演练习。从 `ℝ` 上的 `(a+b)(a+b)`、平方差、立方和，到任意 `CommRing` / `Ring` 里的代入消元、消去律、`mul_zero`，演示 `rw` / `calc` / `ring` / `ring_nf` 几种写法。 |
| `Isosceles.lean` | 完整一点的实战例子：用 `EuclideanGeometry` 证明等腰三角形「三线合一」——中线⟹高、中线⟹角平分线，以及两个逆命题，最后打包成 `isosceles_three_lines`。 |
| `DependentType.lean` | 依赖类型入门：`compose` / `doTwice` 这类多态函数的类型、`#check` 与隐式参数的推断，`List.nil` / `List.cons` / `List.map` 与自定义的 `cons`。 |
| `PropsProof.lean` | 命题即类型（Curry–Howard）练习：蕴含 `→` 与函数应用、肯定前件、`∧` / `∨` 的交换与 `And` / `Or` / `Not` 的构造子和消去子、`¬ p` 即 `p → False`、以及弱化 `p → q → p`。 |
| `lakefile.toml` | 包定义：包名、默认目标、路径依赖、六个 `lean_lib`。 |
| `lake-manifest.json` | 依赖锁文件，由 Lake 生成/维护。 |
| `lean-toolchain` | 固定 Lean 版本。 |

## 模块风格约定

本工程的所有 `.lean` 文件都按 Mathlib / Cslib 的 **module system** 风格书写：

```lean
module

public import Mathlib
public import Cslib

@[expose] public section
```

* 文件第一行必须是 `module`；
* 导入写成 `public import`，这样下游 `import` 本文件时才能看到这些名字；
* 定义和定理放在 `@[expose] public section` 里，否则对下游不可见；
  section 要一路开到文件末尾（`end` 放在最后一行），中途 `end` 会让后面的声明变成私有的。

## 加新文件

1. 新建 `Foo.lean`，按上面的模块风格写；
2. 在 `lakefile.toml` 里把它加成一个库目标：

   ```toml
   [[lean_lib]]
   name = "Foo"
   ```

3. 需要的话把它加进 `defaultTargets`；
4. `lake build`。

文件名就是模块名。包名带连字符（`lean-starter`）在 Lean 里需要写成 `«lean-starter»`，
所以 `lake-manifest.json` 里看到的是 `"name": "«lean-starter»"`，这是正常的。

## 许可

MIT，见 `LICENSE`。
