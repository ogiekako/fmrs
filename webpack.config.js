const fs = require("fs");
const path = require("path");
const HtmlWebpackPlugin = require("html-webpack-plugin");
const WasmPackPlugin = require("@wasm-tool/wasm-pack-plugin");
const webpack = require("webpack");

module.exports = (env, argv) => {
  const isProd = argv && argv.mode === "production";
  const basePath = isProd ? "/fmrs/" : "/";
  return {
    entry: "./app/src/index.tsx",
    output: {
      path: path.join(__dirname, "docs"),
      filename: "main.js",
      publicPath: basePath,
    },
    module: {
      rules: [
        {
          test: /\.tsx?$/,
          use: [
            {
              loader: "babel-loader",
              options: { presets: ["@babel/preset-env", "@babel/react"] },
            },
            {
              loader: "ts-loader",
              options: {
                configFile: path.resolve(__dirname, "app/tsconfig.json"),
              },
            },
          ],
        },
        {
          test: /\.css$/,
          use: ["style-loader", "css-loader"],
        },
        {
          test: /\.sfen$/,
          type: "asset/source",
        },
      ],
    },
    plugins: [
      new HtmlWebpackPlugin({
        template: "./app/public/index.html",
      }),
      new HtmlWebpackPlugin({
        template: "./app/public/index.html",
        filename: "404.html",
      }),
      new HtmlWebpackPlugin({
        template: "./app/public/ogiekako.html",
        filename: "ogiekako.html",
        minify: false,
      }),
      new HtmlWebpackPlugin({
        template: "./app/public/ogiekako.html",
        filename: "ogiekako/index.html",
        minify: false,
      }),
      new HtmlWebpackPlugin({
        template: "./app/public/saizen.html",
        filename: "saizen.html",
        minify: false,
      }),
      new HtmlWebpackPlugin({
        template: "./app/public/saizen.html",
        filename: "saizen/index.html",
        minify: false,
      }),
      new HtmlWebpackPlugin({
        template: "./app/public/futsuu.html",
        filename: "futsuu.html",
        inject: false,
        minify: false,
      }),
      new HtmlWebpackPlugin({
        template: "./app/public/futsuu.html",
        filename: "futsuu/index.html",
        inject: false,
        minify: false,
      }),
      {
        apply(compiler) {
          compiler.hooks.afterEmit.tap("CopyOgpImage", () => {
            fs.copyFileSync(
              path.resolve(__dirname, "app/public/ogiekako-ogp.png"),
              path.resolve(__dirname, "docs/ogiekako-ogp.png")
            );
          });
        },
      },
      new webpack.DefinePlugin({
        FMRS_API_BASE_URL: JSON.stringify(process.env.FMRS_API_BASE_URL || ""),
        FMRS_BASE_PATH: JSON.stringify(basePath),
      }),
      new WasmPackPlugin({
        crateDirectory: path.resolve(__dirname, "rust/wasm"),
        outDir: path.resolve(__dirname, "docs/pkg"),
      }),
    ],
    experiments: {
      asyncWebAssembly: true,
    },
    performance: {
      hints: false,
    },
    devServer: {
      compress: false,
      static: {
        directory: path.join(__dirname, "docs"),
      },
      port: 3000,
      historyApiFallback: true,
      proxy: [
        {
          context: ["/solve", "/solve_saizen", "/fmrs_alive"],
          target: "http://127.0.0.1:1234",
          onProxyReq(proxyReq) {
            proxyReq.removeHeader("accept-encoding");
          },
        },
      ],
    },
    resolve: {
      extensions: [".ts", ".tsx", ".js", ".json"],
    },
    target: "web",
  };
};
