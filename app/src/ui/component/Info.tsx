import { OverlayTrigger, Popover } from "react-bootstrap";
import { BsInfoCircle } from "react-icons/bs";
import * as model from "../../model";

const saizenInfoPopover = (
  <Popover id="saizen-info-popover" style={{ maxWidth: "min(380px, 90vw)" }}>
    <Popover.Header as="h3" style={{ fontSize: "0.95rem" }}>
      最善詰ソルバーの仕様と制限
    </Popover.Header>
    <Popover.Body style={{ fontSize: "0.85rem" }}>
      <ul className="mb-0 ps-3">
        <li>
          <strong>厳密な最善手数（ミニマックス）</strong>:
          攻方は詰手数を最小化、受方は詰手数を最大化（または逃れ・千日手）する厳密なミニマックス最善手数を保証します。
        </li>
        <li>
          <strong>無駄合・駒余り</strong>:
          無駄合および駒余りはともに許容し、純粋に手数のみを最適化します。
        </li>
        <li>
          <strong>基本ルール</strong>:
          攻方の連続王手義務、打ち歩詰め反則、連続王手の千日手は不詰、盤外および攻方持駒以外の駒はすべて受方持駒として扱います。
        </li>
        <li>
          <strong>局面・手数の制約</strong>:
          最大 2000 手まで。壁駒（石）および初形で受方玉に王手がかかっている局面は非対応です。
        </li>
        <li>
          <strong>探索環境</strong>:
          サーバー接続時はサーバー側で解図（1 問あたり最大 10 分）し、接続できない場合はブラウザ内（WebAssembly）にフォールバックします。
        </li>
      </ul>
    </Popover.Body>
  </Popover>
);

export default function Info(props: { mode?: model.SolverMode }) {
  if (props.mode === "saizen") {
    return (
      <div>
        <OverlayTrigger
          trigger="click"
          rootClose
          placement="bottom-end"
          overlay={saizenInfoPopover}
        >
          <button
            type="button"
            className="btn btn-link p-0 border-0 lh-1 text-secondary"
            aria-label="最善詰ソルバーの仕様と制限"
            title="仕様と制限"
          >
            <BsInfoCircle />
          </button>
        </OverlayTrigger>
      </div>
    );
  }
  return (
    <div>
      <a
        href="https://github.com/ogiekako/fmrs?tab=readme-ov-file#%E4%BD%BF%E3%81%84%E6%96%B9"
        target="_blank"
        rel="noreferrer"
      >
        <div>
          <BsInfoCircle className="text-secondary" />
        </div>
      </a>
    </div>
  );
}
